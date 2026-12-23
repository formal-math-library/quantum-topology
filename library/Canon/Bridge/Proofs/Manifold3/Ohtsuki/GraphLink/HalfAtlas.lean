/-
An atlas of star charts from maps of the halves of the nodes and edges of a graph clasper
without leaves and disk-leaves.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.Clasper.HeightSqueeze
import Canon.Lemmas.Clasper.RootedSlab.NodeChart

/-!
# An atlas of star charts from half pieces

A node with the halves of its three bands is the compact plane region
`Manifold3.GraphLink.nodeHalf`; its bands end at the middles `Re ζ = 13/5`, where they meet the
halves that come from the other ends.  Given for every node a smooth map of `ℝ × ℂ` that has
positive Jacobian on the half pieces of height `0` and on the thickened core, such that the maps
at the two ends of an edge agree through the symmetry of the band near its middle and identify
nothing else there, a thin slab over the half pieces is identified only along the middles, and
the maps, with the heights scaled down and continued beyond the middle of a band by the map at
its other end, form an atlas of star charts.

## Main definitions and results

* `Manifold3.GraphLink.nodeHalf`, `Manifold3.GraphLink.nodeCore`,
  `Manifold3.GraphLink.halfSet`: the half piece, its core and their thickenings.
* `Manifold3.GraphLink.HalfRelated`: points of the half pieces to be identified.
* `Manifold3.GraphLink.exists_isAtlas_of_halves`: the atlas.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.GraphLink

open Clasper

/-- A node with the halves of its three bands, as a region of the plane. -/
def nodeHalf : Set ℂ :=
  {z | (‖z‖ ≤ 3 ∨ ∃ k : Fin 3, 0 ≤ ((starRingEnd ℂ) (slotDir k) * z).re ∧
      |((starRingEnd ℂ) (slotDir k) * z).im| ≤ 11 / 5) ∧
    ∀ k : Fin 3, ((starRingEnd ℂ) (slotDir k) * z).re ≤ 13 / 5}

/-- The part of the half piece short of the middles of the bands. -/
def nodeCore : Set ℂ :=
  {z ∈ nodeHalf | ∀ k : Fin 3, ((starRingEnd ℂ) (slotDir k) * z).re ≤ 253 / 100}

/-- The slab of half height `η` over the half piece, thickened to half height `1` over its
core. -/
def halfSet (η : ℝ) : Set (ℝ × ℂ) :=
  {p | p.2 ∈ nodeHalf ∧ (|p.1| ≤ η ∨ |p.1| ≤ 1 ∧ p.2 ∈ nodeCore)}

variable {nn ne : ℕ}

/-- The point `p` of the piece at the node `v` and the point `p'` of the piece at `w` are to be
identified: they are equal, or they are the two views of a point over the middle of the band of
an edge. -/
def HalfRelated (ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (v : Fin nn) (p : ℝ × ℂ) (w : Fin nn) (p' : ℝ × ℂ) : Prop :=
  (v = w ∧ p = p') ∨ ∃ k m q, (v, k) ≠ (w, m) ∧
    (ends (.inr (.inr (v, k)))).1 = (ends (.inr (.inr (w, m)))).1 ∧ q.2.re = 13 / 5 ∧
    p = slotRot k q ∧ p' = slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q)

/-! ### The plane geometry -/

/-- The symmetries of the band keep the height up to sign, reflect the abscissa in `13/5` and
keep the ordinate up to sign. -/
private theorem stdFlip_abs (b : Bool) (q : ℝ × ℂ) :
    |(stdFlip b q).1| = |q.1| ∧ (stdFlip b q).2.re = 26 / 5 - q.2.re ∧
      |(stdFlip b q).2.im| = |q.2.im| := by
  cases b <;> simp [stdFlip]

/-- Beyond `17/10` in the strip of one slot the other abscissas are less than `11/10`. -/
private theorem re_slotRotInv_lt {j k : Fin 3} (h : j ≠ k) {p : ℝ × ℂ}
    (hx : 17 / 10 ≤ (slotRotInv k p).2.re) (hy : |(slotRotInv k p).2.im| ≤ 11 / 5) :
    (slotRotInv j p).2.re < 11 / 10 := by
  have h1 := re_slotRotInv_le h p
  have hs : √3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [abs_nonneg (slotRotInv k p).2.im, Real.sqrt_nonneg 3]

/-- In the half piece the abscissa `11/5` of a slot is passed only in its strip. -/
private theorem abs_im_le_of_mem_nodeHalf {p : ℝ × ℂ} (hp : p.2 ∈ nodeHalf) {k : Fin 3}
    (hx : 11 / 5 ≤ (slotRotInv k p).2.re) : |(slotRotInv k p).2.im| ≤ 11 / 5 := by
  rcases hp.1 with h | ⟨j, hj, hj'⟩
  · rw [← norm_slotRotInv_snd k p] at h
    have hn := Complex.sq_norm (slotRotInv k p).2
    rw [Complex.normSq_apply] at hn
    exact abs_le_of_sq_le_sq (by nlinarith [norm_nonneg (slotRotInv k p).2]) (by norm_num)
  · rcases eq_or_ne k j with rfl | hne
    · exact hj'
    · exfalso
      have hj0 : 0 ≤ (slotRotInv j p).2.re := hj
      have hj1 : |(slotRotInv j p).2.im| ≤ 11 / 5 := hj'
      have h1 := re_slotRotInv_le hne p
      have hs : √3 < 1733 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [abs_nonneg (slotRotInv j p).2.im, Real.sqrt_nonneg 3]

/-- In the domain of a node the abscissa `11/5` of a slot is passed only in its box. -/
private theorem mem_box_of_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {k : Fin 3}
    (hx : 11 / 5 ≤ (slotRotInv k p).2.re) : slotRotInv k p ∈ stdOverlap := by
  rcases mem_disc_or_strip_of_lt_re hp (k := k) (by linarith) with h | ⟨a, -, b, c⟩
  · have hh : |p.1| < 1 := by
      rcases hp with hp | hp
      · exact hp.1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        exact ((mem_slotRot_image i).1 hi).1
    rw [← norm_slotRotInv_snd k p] at h
    have hn := Complex.sq_norm (slotRotInv k p).2
    rw [Complex.normSq_apply] at hn
    refine ⟨hh, by linarith, by nlinarith [norm_nonneg (slotRotInv k p).2], ?_⟩
    exact abs_lt_of_sq_lt_sq (by nlinarith [norm_nonneg (slotRotInv k p).2]) (by norm_num)
  · exact ⟨a, by linarith, b, c⟩

/-- The height of a point of the domain of a node is less than one. -/
private theorem abs_fst_lt_one {p : ℝ × ℂ} (hp : p ∈ nodeDomain) : |p.1| < 1 := by
  rcases hp with hp | hp
  · exact hp.1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ((mem_slotRot_image i).1 hi).1

/-- A point of the domain of a node short of all middles is over the half piece. -/
private theorem snd_mem_nodeHalf {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (h : ∀ k, (slotRotInv k p).2.re ≤ 13 / 5) : p.2 ∈ nodeHalf := by
  refine ⟨?_, h⟩
  rcases hp with hp | hp
  · exact Or.inl hp.2.le
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨-, a, -, c⟩ := (mem_slotRot_image i).1 hi
    exact Or.inr ⟨i, a.le, c.le⟩

/-- A point of the box at a slot lies in the domain of the node. -/
private theorem slotRot_mem_nodeDomain (k : Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot k q ∈ nodeDomain :=
  Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩⟩)

/-- A point of the box at a slot short of the middle is over the half piece. -/
private theorem slotRot_snd_mem_nodeHalf (k : Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap)
    (hre : q.2.re ≤ 13 / 5) : (slotRot k q).2 ∈ nodeHalf := by
  refine snd_mem_nodeHalf (slotRot_mem_nodeDomain k hq) fun j => ?_
  rcases eq_or_ne j k with rfl | hne
  · rwa [slotRotInv_slotRot]
  · have := re_slotRotInv_lt hne (p := slotRot k q) (by rw [slotRotInv_slotRot]; exact hq.2.1.le)
      (by rw [slotRotInv_slotRot]; exact hq.2.2.2.le)
    linarith

/-- The abscissa of a slot is continuous. -/
private theorem continuous_re_slotRotInv (k : Fin 3) :
    Continuous fun p : ℝ × ℂ => (slotRotInv k p).2.re :=
  Complex.continuous_re.comp (continuous_const.mul continuous_snd)

/-- The half piece is compact. -/
theorem isCompact_nodeHalf : IsCompact nodeHalf := by
  have hre : ∀ k : Fin 3, Continuous fun z : ℂ => ((starRingEnd ℂ) (slotDir k) * z).re := fun k =>
    Complex.continuous_re.comp (continuous_const.mul continuous_id)
  have him : ∀ k : Fin 3, Continuous fun z : ℂ => |((starRingEnd ℂ) (slotDir k) * z).im| :=
    fun k => continuous_abs.comp (Complex.continuous_im.comp (continuous_const.mul continuous_id))
  refine (isCompact_closedBall (0 : ℂ) 5).of_isClosed_subset ?_ fun z hz => ?_
  · have e : nodeHalf = ({z : ℂ | ‖z‖ ≤ 3} ∪
        ⋃ k : Fin 3, ({z : ℂ | 0 ≤ ((starRingEnd ℂ) (slotDir k) * z).re} ∩
          {z : ℂ | |((starRingEnd ℂ) (slotDir k) * z).im| ≤ 11 / 5})) ∩
        ⋂ k : Fin 3, {z : ℂ | ((starRingEnd ℂ) (slotDir k) * z).re ≤ 13 / 5} := by
      ext z
      simp [nodeHalf]
    rw [e]
    exact ((isClosed_le continuous_norm continuous_const).union (isClosed_iUnion_of_finite
      fun k => (isClosed_le continuous_const (hre k)).inter
        (isClosed_le (him k) continuous_const))).inter
      (isClosed_iInter fun k => isClosed_le (hre k) continuous_const)
  · rw [mem_closedBall_zero_iff]
    rcases hz.1 with h | ⟨k, h, h'⟩
    · linarith
    · have hn : ‖(starRingEnd ℂ) (slotDir k) * z‖ = ‖z‖ := norm_slotRotInv_snd k (0, z)
      have h2 := hz.2 k
      have h3 := Complex.sq_norm ((starRingEnd ℂ) (slotDir k) * z)
      rw [Complex.normSq_apply, hn] at h3
      rw [abs_le] at h'
      nlinarith [norm_nonneg z]

/-- The thickened half piece is compact. -/
theorem isCompact_halfSet (η : ℝ) : IsCompact (halfSet η) := by
  refine ((isCompact_Icc (a := -max η 1) (b := max η 1)).prod isCompact_nodeHalf).of_isClosed_subset
    ?_ fun p hp => ⟨abs_le.1 ?_, hp.1⟩
  · have hc : IsClosed nodeCore := by
      have e : nodeCore = nodeHalf ∩ ⋂ k : Fin 3,
          {z : ℂ | ((starRingEnd ℂ) (slotDir k) * z).re ≤ 253 / 100} := by
        ext z
        simp [nodeCore]
      rw [e]
      exact isCompact_nodeHalf.isClosed.inter (isClosed_iInter fun k => isClosed_le
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const)
    have ha : Continuous fun p : ℝ × ℂ => |p.1| := continuous_abs.comp continuous_fst
    exact (isCompact_nodeHalf.isClosed.preimage continuous_snd).inter
      ((isClosed_le ha continuous_const).union
        ((isClosed_le ha continuous_const).inter (hc.preimage continuous_snd)))
  · rcases hp.2 with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right h.1

/-- The thickenings grow with the height. -/
theorem halfSet_mono {η η' : ℝ} (h : η ≤ η') : halfSet η ⊆ halfSet η' :=
  fun _ hp => ⟨hp.1, hp.2.imp_left fun h' => h'.trans h⟩

/-- A map with positive Jacobian is injective near a point. -/
private theorem exists_injOn_nhds {F : ℝ × ℂ → ℝ × ℂ} {z : ℝ × ℂ} (h : SmoothPosAt F z) :
    ∃ u ∈ 𝓝 z, InjOn F u := by
  have hstrict := h.1.hasStrictFDerivAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  let L : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (LinearMap.equivOfDetNeZero
    (fderiv ℝ F z : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) h.2.ne').toContinuousLinearEquiv
  have hL : (L : ℝ × ℂ →L[ℝ] ℝ × ℂ) = fderiv ℝ F z := ContinuousLinearMap.ext fun v => rfl
  rw [← hL] at hstrict
  exact ⟨_, (hstrict.toOpenPartialHomeomorph F).open_source.mem_nhds
    hstrict.mem_toOpenPartialHomeomorph_source, (hstrict.toOpenPartialHomeomorph F).injOn⟩

/-- Either symmetry of the band is smooth with positive Jacobian. -/
private theorem smoothPosAt_stdFlip_bool (b : Bool) (q : ℝ × ℂ) :
    SmoothPosAt (stdFlip b) q :=
  ((Clasper.smoothPosAt_stdFlip _).comp (TreeSurgery.smoothPosAt_turn b q)).congr
    (Eventually.of_forall fun p => (stdFlip_eq_turn b p).symm)

/-! ### Thin slabs -/

variable {ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {Φ : Fin nn → ℝ × ℂ → ℝ × ℂ} {δ : ℝ}

/-- The maps agree through the symmetry of the band near the middle of every edge. -/
private def FlipsNear (ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (twist : Fin ne → Bool) (Φ : Fin nn → ℝ × ℂ → ℝ × ℂ) (δ : ℝ) : Prop :=
  ∀ v k w m, (v, k) ≠ (w, m) →
    (ends (.inr (.inr (v, k)))).1 = (ends (.inr (.inr (w, m)))).1 →
    ∀ q : ℝ × ℂ, |q.1| ≤ δ → |q.2.re - 13 / 5| ≤ δ → |q.2.im| ≤ 11 / 5 →
      Φ v (slotRot k q) = Φ w (slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q))

/-- Near two points of the half pieces of height `0` the maps identify only related points. -/
private theorem eventually_halfRelated (hsm : ∀ v, ContDiff ℝ ∞ (Φ v))
    (hdet : ∀ v, ∀ p ∈ halfSet 0, 0 < (fderiv ℝ (Φ v) p).det) (hδ : 0 < δ)
    (hflip : FlipsNear ends twist Φ δ)
    (hinj : ∀ v w, ∀ p ∈ halfSet 0, ∀ p' ∈ halfSet 0,
      Φ v p = Φ w p' → HalfRelated ends twist v p w p')
    (v w : Fin nn) {z : (ℝ × ℂ) × ℝ × ℂ} (hz : z ∈ halfSet 0 ×ˢ halfSet 0) :
    ∀ᶠ x in 𝓝 z, x.1 ∈ halfSet δ → x.2 ∈ halfSet δ → Φ v x.1 = Φ w x.2 →
      HalfRelated ends twist v x.1 w x.2 := by
  obtain ⟨p, p'⟩ := z
  obtain ⟨hp, hp'⟩ := hz
  by_cases heq : Φ v p = Φ w p'
  · obtain ⟨U, hU, hUinj⟩ := exists_injOn_nhds ⟨(hsm w).contDiffAt, hdet w p' hp'⟩
    rcases hinj v w p hp p' hp' heq with ⟨rfl, rfl⟩ | ⟨k, m, q, hne, he, hq, rfl, rfl⟩
    · filter_upwards [continuousAt_fst.preimage_mem_nhds hU,
        continuousAt_snd.preimage_mem_nhds hU] with x h1 h2 _ _ h
      exact Or.inl ⟨rfl, hUinj h1 h2 h⟩
    · set G := fun y => slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) (slotRotInv k y))
      have hG : ContinuousAt G (slotRot k q) :=
        ((smoothPosAt_slotRot m _).comp ((smoothPosAt_stdFlip_bool _ _).comp
          (smoothPosAt_slotRotInv k _))).continuousAt
      have hGp : G (slotRot k q) =
          slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q) := by
        simp [G, slotRotInv_slotRot]
      have hX : ∀ᶠ y in 𝓝 (slotRot k q), |(slotRotInv k y).2.re - 13 / 5| < min δ (1 / 50) :=
        ((continuous_re_slotRotInv k).sub continuous_const).abs.continuousAt.eventually_lt
          continuousAt_const (by simp [slotRotInv_slotRot, hq, hδ])
      filter_upwards [continuousAt_fst.eventually hX,
        continuousAt_fst.eventually (hG.eventually_mem (by rw [hGp]; exact hU)),
        continuousAt_snd.preimage_mem_nhds hU] with x hx hGx h2 h1δ h2δ h
      obtain ⟨hx1, hx2⟩ := lt_min_iff.1 hx
      rw [abs_lt] at hx2
      have hy := abs_im_le_of_mem_nodeHalf h1δ.1 (k := k) (by linarith)
      have hh : |x.1.1| ≤ δ := h1δ.2.resolve_right fun h' => by
        have : (slotRotInv k x.1).2.re ≤ 253 / 100 := h'.2.2 k
        linarith
      have e := hflip v k w m hne he (slotRotInv k x.1) hh hx1.le hy
      rw [slotRot_slotRotInv] at e
      have e2 : G x.1 = x.2 := hUinj hGx h2 (e.symm.trans h)
      have e3 := h2δ.1.2 m
      change (slotRotInv m x.2).2.re ≤ 13 / 5 at e3
      rw [← e2, slotRotInv_slotRot, (stdFlip_abs _ _).2.1] at e3
      exact Or.inr ⟨k, m, slotRotInv k x.1, hne, he,
        le_antisymm (h1δ.1.2 k) (by linarith), (slotRot_slotRotInv k _).symm, e2.symm⟩
  · filter_upwards [(isClosed_eq ((hsm v).continuous.comp continuous_fst)
      ((hsm w).continuous.comp continuous_snd)).isOpen_compl.mem_nhds heq] with x hx _ _ h
    exact absurd h hx

/-- A thin slab is identified only along the middles and has positive Jacobian. -/
private theorem exists_thin_halfSet (hsm : ∀ v, ContDiff ℝ ∞ (Φ v))
    (hdet : ∀ v, ∀ p ∈ halfSet 0, 0 < (fderiv ℝ (Φ v) p).det) (hδ : 0 < δ)
    (hflip : FlipsNear ends twist Φ δ)
    (hinj : ∀ v w, ∀ p ∈ halfSet 0, ∀ p' ∈ halfSet 0,
      Φ v p = Φ w p' → HalfRelated ends twist v p w p') :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ δ ∧
      (∀ v w, ∀ p ∈ halfSet η, ∀ p' ∈ halfSet η,
        Φ v p = Φ w p' → HalfRelated ends twist v p w p') ∧
      ∀ v, ∀ p ∈ halfSet η, 0 < (fderiv ℝ (Φ v) p).det := by
  let K : ℕ → Set ((ℝ × ℂ) × ℝ × ℂ) := fun n =>
    halfSet (1 / ((n : ℝ) + 1)) ×ˢ halfSet (1 / ((n : ℝ) + 1))
  have hlim : ∀ p, (∀ n : ℕ, p ∈ halfSet (1 / ((n : ℝ) + 1))) → p ∈ halfSet 0 := by
    intro p hp
    refine ⟨(hp 0).1, ?_⟩
    by_cases h : |p.1| ≤ 1 ∧ p.2 ∈ nodeCore
    · exact Or.inr h
    · exact Or.inl (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
        fun n => (hp n).2.resolve_right h)
  have hdir : Directed (· ⊇ ·) K := by
    refine Antitone.directed_ge fun a b hab => ?_
    have := halfSet_mono (Nat.one_div_le_one_div (α := ℝ) hab)
    exact prod_mono this this
  have hU : ∀ x ∈ ⋂ n, K n, {x : (ℝ × ℂ) × ℝ × ℂ | (∀ v w, x.1 ∈ halfSet δ → x.2 ∈ halfSet δ →
      Φ v x.1 = Φ w x.2 → HalfRelated ends twist v x.1 w x.2) ∧
      ∀ v, 0 < (fderiv ℝ (Φ v) x.1).det} ∈ 𝓝 x := by
    intro x hx
    have h1 : x.1 ∈ halfSet 0 := hlim _ fun n => (mem_iInter.1 hx n).1
    have h2 : x.2 ∈ halfSet 0 := hlim _ fun n => (mem_iInter.1 hx n).2
    refine (eventually_all.2 fun v => eventually_all.2 fun w => ?_).and
      (eventually_all.2 fun v => ?_)
    · exact eventually_halfRelated hsm hdet hδ hflip hinj v w ⟨h1, h2⟩
    · exact ((ContinuousLinearMap.continuous_det.comp
        ((hsm v).continuous_fderiv (by simp))).comp continuous_fst).continuousAt.eventually_const_lt
        (hdet v _ h1)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hdir
    (fun n => (isCompact_halfSet _).prod (isCompact_halfSet _)) hU
  have hle : ∀ {p}, p ∈ halfSet (min δ (1 / ((n : ℝ) + 1))) →
      p ∈ halfSet δ ∧ p ∈ halfSet (1 / ((n : ℝ) + 1)) := fun hp =>
    ⟨halfSet_mono (min_le_left _ _) hp, halfSet_mono (min_le_right _ _) hp⟩
  refine ⟨min δ (1 / ((n : ℝ) + 1)), lt_min hδ (by positivity),
    (min_le_right _ _).trans ?_, min_le_left _ _, fun v w p hp p' hp' h => ?_, fun v p hp => ?_⟩
  · rw [div_le_one (by positivity)]
    simp
  · exact (hn (show (p, p') ∈ K n from ⟨(hle hp).2, (hle hp').2⟩)).1 v w (hle hp).1 (hle hp').1 h
  · exact (hn (show (p, p) ∈ K n from ⟨(hle hp).2, (hle hp).2⟩)).2 v

/-! ### The charts -/

/-- The place at the other end of the edge at a place. -/
private def mate (ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (x : Fin nn × Fin 3) :
    Fin nn × Fin 3 :=
  Sum.elim Fin.elim0 (Sum.elim Fin.elim0 id)
    (ends.symm ((ends (.inr (.inr x))).1, !(ends (.inr (.inr x))).2))

/-- The place at the other end lies on the same edge with the other end marked. -/
private theorem ends_mate (x : Fin nn × Fin 3) :
    ends (.inr (.inr (mate ends x))) = ((ends (.inr (.inr x))).1, !(ends (.inr (.inr x))).2) := by
  unfold mate
  rcases h : ends.symm ((ends (.inr (.inr x))).1, !(ends (.inr (.inr x))).2) with l | d | y
  · exact l.elim0
  · exact d.elim0
  · rw [← ends.apply_symm_apply ((ends (.inr (.inr x))).1, _), h]
    rfl

/-- The place at the other end lies on the same edge. -/
private theorem fst_ends_mate (x : Fin nn × Fin 3) :
    (ends (.inr (.inr (mate ends x)))).1 = (ends (.inr (.inr x))).1 := by
  rw [ends_mate]

/-- The place at the other end is a different place. -/
private theorem mate_ne (x : Fin nn × Fin 3) : mate ends x ≠ x := fun h => by
  have := congrArg Prod.snd (ends_mate (ends := ends) x)
  rw [h] at this
  simp at this

/-- A different place of the same edge is the place at the other end. -/
private theorem eq_mate {x y : Fin nn × Fin 3} (hne : x ≠ y)
    (he : (ends (.inr (.inr x))).1 = (ends (.inr (.inr y))).1) : y = mate ends x := by
  have h : ends (.inr (.inr y)) = ends (.inr (.inr (mate ends x))) := by
    rw [ends_mate]
    refine Prod.ext he.symm (Bool.eq_not.2 fun h => hne ?_)
    simpa using ends.injective (Prod.ext he h.symm)
  simpa using ends.injective h

/-- The map of a node with the heights scaled by `η`. -/
private def halfMap (Φ : Fin nn → ℝ × ℂ → ℝ × ℂ) (η : ℝ) (v : Fin nn) (p : ℝ × ℂ) : ℝ × ℂ :=
  Φ v (heightMap (fun h => η * h) p)

/-- The point over the band at a place, seen from the other end of its edge. -/
private def across (ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (twist : Fin ne → Bool) (v : Fin nn) (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  slotRot (mate ends (v, k)).2 (stdFlip (twist (ends (.inr (.inr (v, k)))).1) (slotRotInv k p))

open Classical in
/-- The chart of a node: the scaled map up to the middles, continued by the map at the other
end. -/
private def halfChart (ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (twist : Fin ne → Bool) (Φ : Fin nn → ℝ × ℂ → ℝ × ℂ) (η : ℝ) (v : Fin nn) (p : ℝ × ℂ) :
    ℝ × ℂ :=
  if h : ∃ k : Fin 3, 13 / 5 < (slotRotInv k p).2.re then
    halfMap Φ η (mate ends (v, h.choose)).1 (across ends twist v h.choose p)
  else halfMap Φ η v p

/-- Short of all three middles the chart is the scaled map of the node. -/
private theorem halfChart_of_le {η : ℝ} {v : Fin nn} {p : ℝ × ℂ}
    (h : ∀ k, (slotRotInv k p).2.re ≤ 13 / 5) :
    halfChart ends twist Φ η v p = halfMap Φ η v p :=
  dif_neg fun ⟨k, hk⟩ => not_lt.2 (h k) hk

/-- Beyond the middle of a band the chart is the scaled map of the node at the other end. -/
private theorem halfChart_of_lt {η : ℝ} {v : Fin nn} {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {k : Fin 3}
    (h : 13 / 5 < (slotRotInv k p).2.re) :
    halfChart ends twist Φ η v p = halfMap Φ η (mate ends (v, k)).1 (across ends twist v k p) := by
  have hex : ∃ j : Fin 3, 13 / 5 < (slotRotInv j p).2.re := ⟨k, h⟩
  rw [halfChart, dif_pos hex]
  obtain rfl : hex.choose = k := by
    by_contra hne
    have := re_slotRotInv_le_of_ne hp hne (by linarith)
    linarith [hex.choose_spec]
  rfl

/-- Beyond the middle the other end sees a point of its box short of the middle. -/
private theorem across_mem {v : Fin nn} {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (h : 13 / 5 < (slotRotInv k p).2.re) :
    slotRotInv (mate ends (v, k)).2 (across ends twist v k p) ∈ stdOverlap ∧
      (slotRotInv (mate ends (v, k)).2 (across ends twist v k p)).2.re < 13 / 5 ∧
      (across ends twist v k p).2 ∈ nodeHalf := by
  have hb := mem_box_of_mem_nodeDomain hp (k := k) (by linarith)
  have hre := (stdFlip_abs (twist (ends (.inr (.inr (v, k)))).1) (slotRotInv k p)).2.1
  rw [across, slotRotInv_slotRot]
  exact ⟨stdOverlap_stdFlip_mem _ hb, by linarith,
    slotRot_snd_mem_nodeHalf _ (stdOverlap_stdFlip_mem _ hb) (by linarith)⟩

/-- Scaling keeps the slab. -/
private theorem heightMap_mem_halfSet {η : ℝ} (hη : 0 < η) {p : ℝ × ℂ} (h1 : |p.1| ≤ 1)
    (h2 : p.2 ∈ nodeHalf) : heightMap (fun h => η * h) p ∈ halfSet η := by
  refine ⟨h2, Or.inl ?_⟩
  show |η * p.1| ≤ η
  rw [abs_mul, abs_of_pos hη]
  exact mul_le_of_le_one_right hη.le h1

/-- The scaled maps at the two ends of an edge agree near its middle. -/
private theorem halfMap_eq_across (hflip : FlipsNear ends twist Φ δ) {η : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) {v : Fin nn} {k : Fin 3} {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hx : |(slotRotInv k p).2.re - 13 / 5| ≤ min δ (2 / 5)) :
    halfMap Φ η v p = halfMap Φ η (mate ends (v, k)).1 (across ends twist v k p) := by
  obtain ⟨hx1, hx2⟩ := le_min_iff.1 hx
  rw [abs_le] at hx2
  have hb := mem_box_of_mem_nodeDomain hp (k := k) (by linarith)
  have hh : |η * p.1| ≤ δ := by
    rw [abs_mul, abs_of_pos hη]
    exact (mul_le_of_le_one_right hη.le (abs_fst_lt_one hp).le).trans hηδ
  have e := hflip v k (mate ends (v, k)).1 (mate ends (v, k)).2 (mate_ne (v, k)).symm
    (fst_ends_mate (v, k)).symm (heightMap (fun h => η * h) (slotRotInv k p)) hh hx1 hb.2.2.2.le
  rw [← heightMap_slotRot, slotRot_slotRotInv, ← heightMap_stdFlip (fun _ => by ring),
    ← heightMap_slotRot] at e
  exact e

/-- The chart of a node is smooth with positive Jacobian on its domain. -/
private theorem smoothPosAt_halfChart (hsm : ∀ v, ContDiff ℝ ∞ (Φ v)) (hδ : 0 < δ)
    (hflip : FlipsNear ends twist Φ δ) {η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (hdet : ∀ v, ∀ p ∈ halfSet η, 0 < (fderiv ℝ (Φ v) p).det) (v : Fin nn) {p : ℝ × ℂ}
    (hp : p ∈ nodeDomain) : SmoothPosAt (halfChart ends twist Φ η v) p := by
  have hmap : ∀ (w : Fin nn) (r : ℝ × ℂ), |r.1| ≤ 1 → r.2 ∈ nodeHalf →
      SmoothPosAt (halfMap Φ η w) r := fun w r h1 h2 =>
    SmoothPosAt.comp (F := heightMap fun h => η * h)
      ⟨(hsm w).contDiffAt, hdet w _ (heightMap_mem_halfSet hη h1 h2)⟩
      (smoothPosAt_heightMap (contDiff_const.mul contDiff_id)
        (fun h => ⟨η, hη, by simpa using (hasDerivAt_id h).const_mul η⟩) r)
  have hD := isOpen_nodeDomain.mem_nhds hp
  by_cases h : ∃ k, 13 / 5 < (slotRotInv k p).2.re
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h1, -, h3⟩ := across_mem (ends := ends) (twist := twist) (v := v) hp hk
    refine SmoothPosAt.congr (SmoothPosAt.comp (F := across ends twist v k)
      (hmap (mate ends (v, k)).1 _ h1.1.le h3) ((smoothPosAt_slotRot _ _).comp
        ((smoothPosAt_stdFlip_bool _ _).comp (smoothPosAt_slotRotInv k _)))) ?_
    filter_upwards [hD, (isOpen_lt continuous_const (continuous_re_slotRotInv k)).mem_nhds hk]
      with y hy hyk
    exact (halfChart_of_lt hy hyk).symm
  · simp only [not_exists, not_lt] at h
    refine (hmap v p (abs_fst_lt_one hp).le (snd_mem_nodeHalf hp h)).congr ?_
    have hall : ∀ᶠ y in 𝓝 p, ∀ k, (slotRotInv k y).2.re < 13 / 5 + min δ (2 / 5) :=
      eventually_all.2 fun k => (continuous_re_slotRotInv k).continuousAt.eventually_lt_const
        (by linarith [h k, lt_min hδ (show (0 : ℝ) < 2 / 5 by norm_num)])
    filter_upwards [hD, hall] with y hy hyall
    by_cases hy' : ∃ k, 13 / 5 < (slotRotInv k y).2.re
    · obtain ⟨k, hk⟩ := hy'
      rw [halfChart_of_lt hy hk]
      exact halfMap_eq_across hflip hη hηδ hy
        (abs_le.2 ⟨by linarith [hyall k], by linarith [hyall k]⟩)
    · simp only [not_exists, not_lt] at hy'
      exact (halfChart_of_le hy').symm

/-- The charts at the two ends of an edge agree on its box. -/
private theorem halfChart_flip (hflip : FlipsNear ends twist Φ δ) {η : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : 0 < δ) (v : Fin nn) (k : Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    halfChart ends twist Φ η v (slotRot k q) = halfChart ends twist Φ η (mate ends (v, k)).1
      (slotRot (mate ends (v, k)).2 (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q)) := by
  have key : ∀ (v : Fin nn) (k : Fin 3) (q : ℝ × ℂ), q ∈ stdOverlap → 13 / 5 ≤ q.2.re →
      halfChart ends twist Φ η v (slotRot k q) = halfChart ends twist Φ η (mate ends (v, k)).1
        (slotRot (mate ends (v, k)).2 (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q)) := by
    intro v k q hq hge
    have hf := stdOverlap_stdFlip_mem (twist (ends (.inr (.inr (v, k)))).1) hq
    have hre := (stdFlip_abs (twist (ends (.inr (.inr (v, k)))).1) q).2.1
    have hacr : across ends twist v k (slotRot k q) = slotRot (mate ends (v, k)).2
        (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q) := by
      rw [across, slotRotInv_slotRot]
    rw [halfChart_of_le (slotRot_snd_mem_nodeHalf _ hf (by linarith)).2]
    rcases hge.eq_or_lt with heq | hlt
    · rw [halfChart_of_le (slotRot_snd_mem_nodeHalf k hq heq.ge).2,
        halfMap_eq_across hflip hη hηδ (slotRot_mem_nodeDomain k hq) (k := k)
          (by rw [slotRotInv_slotRot, ← heq]; norm_num [hδ.le]), hacr]
    · rw [halfChart_of_lt (slotRot_mem_nodeDomain k hq) (by rwa [slotRotInv_slotRot]), hacr]
  rcases le_or_gt (13 / 5) q.2.re with h | h
  · exact key v k q hq h
  · have hm : mate ends (mate ends (v, k)) = (v, k) :=
      (eq_mate (mate_ne (v, k)) (fst_ends_mate (v, k))).symm
    have := key (mate ends (v, k)).1 (mate ends (v, k)).2
      (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q) (stdOverlap_stdFlip_mem _ hq)
      (by rw [(stdFlip_abs _ _).2.1]; linarith)
    rw [Prod.mk.eta, hm, fst_ends_mate, stdFlip_stdFlip] at this
    exact this.symm

/-- Scaling the heights changes no relation. -/
private theorem halfRelated_of_heightMap {η : ℝ} (hη : η ≠ 0) {v w : Fin nn} {p p' : ℝ × ℂ}
    (h : HalfRelated ends twist v (heightMap (fun h => η * h) p) w
      (heightMap (fun h => η * h) p')) : HalfRelated ends twist v p w p' := by
  have hinj : Injective (heightMap fun h => η * h) := fun x y e => by
    simpa [heightMap, Prod.ext_iff, hη] using e
  rcases h with ⟨hv, h⟩ | ⟨k, m, q, hne, he, hq, h1, h2⟩
  · exact Or.inl ⟨hv, hinj h⟩
  · have hq' : q = heightMap (fun h => η * h) (slotRotInv k p) :=
      ((slotRot_eq_iff k).1 h1.symm).trans rfl
    subst hq'
    rw [← heightMap_stdFlip (fun _ => by ring), ← heightMap_slotRot] at h2
    exact Or.inr ⟨k, m, slotRotInv k p, hne, he, hq, (slotRot_slotRotInv k p).symm, hinj h2⟩

/-- What the chart at a point is, seen from the side short of the middle. -/
private theorem exists_short_side (η : ℝ) (v : Fin nn) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    ∃ u r, halfChart ends twist Φ η v p = halfMap Φ η u r ∧ r ∈ nodeDomain ∧ r.2 ∈ nodeHalf ∧
      ((u = v ∧ r = p) ∨ ∃ k, 13 / 5 < (slotRotInv k p).2.re ∧
        u = (mate ends (v, k)).1 ∧ r = across ends twist v k p) := by
  by_cases h : ∃ k, 13 / 5 < (slotRotInv k p).2.re
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h1, -, h3⟩ := across_mem (ends := ends) (twist := twist) (v := v) hp hk
    refine ⟨_, _, halfChart_of_lt hp hk, ?_, h3, Or.inr ⟨k, hk, rfl, rfl⟩⟩
    rw [← slotRot_slotRotInv (mate ends (v, k)).2 (across ends twist v k p)]
    exact slotRot_mem_nodeDomain _ h1
  · simp only [not_exists, not_lt] at h
    exact ⟨v, p, halfChart_of_le h, hp, snd_mem_nodeHalf hp h, Or.inl ⟨rfl, rfl⟩⟩

/-- Two points with the same image are the same or correspond over the box of an edge. -/
private theorem eq_or_exists_of_halfChart_eq {η : ℝ} (hη : 0 < η)
    (hinj : ∀ v w, ∀ p ∈ halfSet η, ∀ p' ∈ halfSet η,
      Φ v p = Φ w p' → HalfRelated ends twist v p w p')
    {v w : Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ nodeDomain) (hp' : p' ∈ nodeDomain)
    (h : halfChart ends twist Φ η v p = halfChart ends twist Φ η w p') :
    (v = w ∧ p = p') ∨ ∃ k m, (v, k) ≠ (w, m) ∧
      (ends (.inr (.inr (v, k)))).1 = (ends (.inr (.inr (w, m)))).1 ∧ ∃ q ∈ stdOverlap,
        p = slotRot k q ∧
          p' = slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q) := by
  obtain ⟨u, r, e1, hr, hrh, hside⟩ :=
    exists_short_side (ends := ends) (twist := twist) (Φ := Φ) η v hp
  obtain ⟨u', r', e2, hr', hrh', hside'⟩ :=
    exists_short_side (ends := ends) (twist := twist) (Φ := Φ) η w hp'
  rw [e1, e2] at h
  have hR := halfRelated_of_heightMap hη.ne'
    (hinj u u' _ (heightMap_mem_halfSet hη (abs_fst_lt_one hr).le hrh) _
      (heightMap_mem_halfSet hη (abs_fst_lt_one hr').le hrh') h)
  -- a point seen from beyond the middle is over no middle
  have hoff : ∀ {v : Fin nn} {k : Fin 3} {p : ℝ × ℂ}, p ∈ nodeDomain →
      13 / 5 < (slotRotInv k p).2.re →
      ∀ j, (slotRotInv j (across ends twist v k p)).2.re < 13 / 5 := by
    intro v k p hp hk j
    obtain ⟨h1, h2, -⟩ := across_mem (ends := ends) (twist := twist) (v := v) hp hk
    rcases eq_or_ne j (mate ends (v, k)).2 with rfl | hne
    · exact h2
    · linarith [re_slotRotInv_lt hne h1.2.1.le h1.2.2.2.le]
  rcases hR with ⟨rfl, rfl⟩ | ⟨k, m, q, hne, he, hq, rfl, rfl⟩
  · rcases hside with ⟨rfl, rfl⟩ | ⟨k, hk, hu, hr0⟩ <;>
      rcases hside' with ⟨hu', hr0'⟩ | ⟨k', hk', hu', hr0'⟩
    · exact Or.inl ⟨hu', hr0'⟩
    · -- the second point is beyond the middle
      right
      refine ⟨(mate ends (w, k')).2, k', ?_, ?_, stdFlip (twist (ends (.inr (.inr (w, k')))).1)
        (slotRotInv k' p'), stdOverlap_stdFlip_mem _
          (mem_box_of_mem_nodeDomain hp' (by linarith)), ?_, ?_⟩
      · rw [hu', Prod.mk.eta]; exact mate_ne (w, k')
      · rw [hu', Prod.mk.eta]; exact fst_ends_mate (w, k')
      · exact hr0'
      · rw [hu', Prod.mk.eta, fst_ends_mate, stdFlip_stdFlip, slotRot_slotRotInv]
    · -- the first point is beyond the middle
      right
      subst hu' hr0'
      refine ⟨k, (mate ends (v, k)).2, ?_, ?_, slotRotInv k p,
        mem_box_of_mem_nodeDomain hp (by linarith), (slotRot_slotRotInv k p).symm, hr0⟩
      · rw [hu, Prod.mk.eta]; exact (mate_ne (v, k)).symm
      · rw [hu, Prod.mk.eta]; exact (fst_ends_mate (v, k)).symm
    · -- both are beyond the middle
      left
      obtain ⟨h1, -, -⟩ := across_mem (ends := ends) (twist := twist) (v := v) hp hk
      obtain ⟨h1', -, -⟩ := across_mem (ends := ends) (twist := twist) (v := w) hp' hk'
      rw [← hr0] at h1
      rw [← hr0'] at h1'
      have hm : (mate ends (v, k)).2 = (mate ends (w, k')).2 := by
        by_contra hne
        linarith [re_slotRotInv_lt hne h1'.2.1.le h1'.2.2.2.le, h1.2.1]
      have hmm : mate ends (v, k) = mate ends (w, k') := Prod.ext (hu.symm.trans hu') hm
      obtain ⟨rfl, rfl⟩ : v = w ∧ k = k' := by
        have a := eq_mate (mate_ne (v, k)) (fst_ends_mate (ends := ends) (v, k))
        have b := eq_mate (mate_ne (w, k')) (fst_ends_mate (ends := ends) (w, k'))
        rw [hmm, ← b] at a
        exact Prod.ext_iff.1 a
      refine ⟨rfl, ?_⟩
      have e := hr0.symm.trans hr0'
      rw [across, across, (slotRot_injective _).eq_iff] at e
      simpa [stdFlip_stdFlip, slotRot_slotRotInv] using
        congrArg (fun q => slotRot k (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q)) e
  · -- over a middle neither point is seen from beyond
    rcases hside with ⟨rfl, hr0⟩ | ⟨j, hj, -, hr0⟩
    · rcases hside' with ⟨rfl, hr0'⟩ | ⟨j, hj, -, hr0'⟩
      · refine Or.inr ⟨k, m, hne, he, q, ?_, hr0.symm, hr0'.symm⟩
        have := mem_box_of_mem_nodeDomain hr (k := k)
          (by rw [slotRotInv_slotRot, hq]; norm_num)
        rwa [slotRotInv_slotRot] at this
      · have := hoff (v := w) hp' hj m
        rw [← hr0', slotRotInv_slotRot, (stdFlip_abs _ _).2.1, hq] at this
        norm_num at this
    · have := hoff (v := v) hp hj k
      rw [← hr0, slotRotInv_slotRot, hq] at this
      exact absurd this (lt_irrefl _)

/-- **An atlas from half pieces.** Smooth maps of the nodes that are local diffeomorphisms
keeping the orientation on the half pieces, agree through the symmetries of the bands near their
middles and identify nothing else, give a thin slab that is identified only along the middles,
and an atlas of star charts which over the half pieces is given by the maps with the heights
scaled down. -/
theorem exists_isAtlas_of_halves (ends : Fin 0 ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (twist : Fin ne → Bool) (Φ : Fin nn → ℝ × ℂ → ℝ × ℂ) (hsm : ∀ v, ContDiff ℝ ∞ (Φ v))
    (hdet : ∀ v, ∀ p ∈ halfSet 0, 0 < (fderiv ℝ (Φ v) p).det)
    (hflip : ∃ δ > 0, ∀ v k w m, (v, k) ≠ (w, m) →
      (ends (.inr (.inr (v, k)))).1 = (ends (.inr (.inr (w, m)))).1 →
      ∀ q : ℝ × ℂ, |q.1| ≤ δ → |q.2.re - 13 / 5| ≤ δ → |q.2.im| ≤ 11 / 5 →
        Φ v (slotRot k q) =
          Φ w (slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q)))
    (hinj : ∀ v w, ∀ p ∈ halfSet 0, ∀ p' ∈ halfSet 0,
      Φ v p = Φ w p' → HalfRelated ends twist v p w p') :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      (∀ v w, ∀ p ∈ halfSet η, ∀ p' ∈ halfSet η,
        Φ v p = Φ w p' → HalfRelated ends twist v p w p') ∧
      (∀ v, ∀ p ∈ halfSet η, 0 < (fderiv ℝ (Φ v) p).det) ∧
      ∃ χ : Fin 0 ⊕ Fin 0 ⊕ Fin nn → ℝ × ℂ → ℝ × ℂ,
        IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) ∅
          (fun l => l.elim0) (fun d => d.elim0) (fun v => χ (.inr (.inr v)) '' stdDisc)
          (fun e => χ (endConstituent (ends.symm (e, false))) ''
            (slotRot (endSlot (ends.symm (e, false))) '' stdBand))
          ends twist χ ∧
        ∀ v, ∀ p ∈ nodeDomain, p.2 ∈ nodeHalf → χ (.inr (.inr v)) p = Φ v (η * p.1, p.2) := by
  obtain ⟨δ, hδ, hflip⟩ := hflip
  obtain ⟨η, hη, hη1, hηδ, hinjη, hdetη⟩ := exists_thin_halfSet hsm hdet hδ hflip hinj
  refine ⟨η, hη, hη1, hinjη, hdetη, Sum.elim (fun l => l.elim0) (Sum.elim (fun d => d.elim0)
    (halfChart ends twist Φ η)), ?_, fun v p _ hh => halfChart_of_le hh.2⟩
  have hpos : ∀ v, ∀ p ∈ nodeDomain, SmoothPosAt (halfChart ends twist Φ η v) p :=
    fun v p hp => smoothPosAt_halfChart hsm hδ hflip hη hηδ hdetη v hp
  have hagree : ∀ v k w m, (v, k) ≠ (w, m) →
      (ends (.inr (.inr (v, k)))).1 = (ends (.inr (.inr (w, m)))).1 → ∀ q ∈ stdOverlap,
      halfChart ends twist Φ η v (slotRot k q) = halfChart ends twist Φ η w
        (slotRot m (stdFlip (twist (ends (.inr (.inr (v, k)))).1) q)) := by
    intro v k w m hne he q hq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_mate hne he)
    exact halfChart_flip hflip hη hηδ hδ v k hq
  refine ⟨?_, ?_, fun l => l.elim0, fun d => d.elim0, fun v => rfl, ?_, ?_,
    fun l => l.elim0, fun v p _ => Set.notMem_empty _, fun d => d.elim0⟩
  · rintro (l | d | v) p hp
    exacts [l.elim0, d.elim0, (hpos v p hp).contMDiffAt.contMDiffWithinAt]
  · rintro (l | d | v) p hp
    exacts [l.elim0, d.elim0,
      ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, (hpos v p hp).preservesAt⟩]
  · rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · exact d.elim0
    obtain ⟨⟨w, m⟩, hwm⟩ : ∃ y, ends.symm ((ends (.inr (.inr (v, k)))).1, false) =
        .inr (.inr y) := by
      rcases ends.symm ((ends (.inr (.inr (v, k)))).1, false) with l | d | y
      exacts [l.elim0, d.elim0, ⟨y, rfl⟩]
    have he : (ends (.inr (.inr (w, m)))).1 = (ends (.inr (.inr (v, k)))).1 := by
      rw [← hwm, ends.apply_symm_apply]
    simp only [hwm]
    show halfChart ends twist Φ η w '' (slotRot m '' stdBand) =
      halfChart ends twist Φ η v '' (slotRot k '' stdBand)
    rcases eq_or_ne (w, m) (v, k) with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rfl
    have hsub : ∀ q ∈ stdBand, q ∈ stdOverlap := fun q hq =>
      ⟨by rw [hq.1]; norm_num, by linarith [hq.2.1], by linarith [hq.2.2.1],
        hq.2.2.2.trans_lt (by norm_num)⟩
    simp only [image_image]
    conv_rhs => rw [← stdFlip_image_stdBand (twist (ends (.inr (.inr (w, m)))).1), image_image]
    exact image_congr fun q hq => hagree w m v k h he q (hsub q hq)
  · rintro (l | d | v) (l' | d' | w) p p' hp hp'
    case inr.inr.inr.inr =>
      constructor
      · intro h
        rcases eq_or_exists_of_halfChart_eq hη hinjη hp hp' h with
          ⟨rfl, rfl⟩ | ⟨k, m, hne, he, q, hq, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨.inr (.inr (v, k)), .inr (.inr (w, m)), by simpa using hne, he, rfl, rfl,
            q, hq, rfl, rfl⟩
      · rintro (⟨hc, rfl⟩ | ⟨x, y, hxy, he, hx, hy, q, hq, rfl, rfl⟩)
        · rw [hc]
        · rcases x with l | d | ⟨v', k⟩
          · exact l.elim0
          · exact d.elim0
          rcases y with l | d | ⟨w', m⟩
          · exact l.elim0
          · exact d.elim0
          obtain rfl : v' = v := by simpa [endConstituent] using hx
          obtain rfl : w' = w := by simpa [endConstituent] using hy
          exact hagree v' k w' m (by simpa using hxy) he q hq
    all_goals first | exact l.elim0 | exact d.elim0 | exact l'.elim0 | exact d'.elim0

end Manifold3.GraphLink

end
