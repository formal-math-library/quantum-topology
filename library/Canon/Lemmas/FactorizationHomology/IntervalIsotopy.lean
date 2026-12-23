/-
Isotopy equivalences among the disks in an interval.
-/
import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Isotopy equivalences among the disks in an interval

An inclusion of disc-like open subsets of an interval `J` is an isotopy equivalence when it deforms
to a homeomorphism through open embeddings.  These are the inclusions that are bijective on the
components and keep the ends of `J`: in the coordinate `arctan` a smaller interval is stretched to a
larger one by increasing affine maps.  So the locally constant maps on the disks in `J` are those
that invert the inclusions isotopic to a homeomorphism.

## Main results

* `FactorizationHomology.IntervalOp.isIsotopyEquivalence_iff_exists_isotopy`
* `FactorizationHomology.IntervalOp.isLocallyConstant_iff_forall_isotopy`
-/

universe u

open SSet InfinityCat
open Set Topology Filter

namespace FactorizationHomology.IntervalOp

variable {J K U V I I' : Set ℝ} {x y : ℝ}

/-- In an interval a neighbourhood of a point that is not the least one has smaller points. -/
theorem isLeast_or_exists_lt (hJ : J.OrdConnected) (hx : x ∈ J) (hK : K ∈ 𝓝[J] x) :
    IsLeast J x ∨ ∃ c ∈ K, c < x := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ J, y < x := by
    by_contra! h'
    exact h ⟨hx, h'⟩
  have h1 : K ∈ 𝓝[<] x := by
    filter_upwards [nhdsWithin_le_nhds (mem_nhdsWithin_iff_eventually.1 hK), Ioo_mem_nhdsLT hyx]
      with z hz hz' using hz (hJ.out hy hx ⟨hz'.1.le, hz'.2.le⟩)
  obtain ⟨c, hc, hcx⟩ := Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
  exact ⟨c, hc, hcx⟩

/-- In an interval a neighbourhood of a point that is not the greatest one has larger points. -/
theorem isGreatest_or_exists_lt (hJ : J.OrdConnected) (hx : x ∈ J) (hK : K ∈ 𝓝[J] x) :
    IsGreatest J x ∨ ∃ c ∈ K, x < c := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ J, x < y := by
    by_contra! h'
    exact h ⟨hx, h'⟩
  have h1 : K ∈ 𝓝[>] x := by
    filter_upwards [nhdsWithin_le_nhds (mem_nhdsWithin_iff_eventually.1 hK), Ioo_mem_nhdsGT hyx]
      with z hz hz' using hz (hJ.out hx hy ⟨hz'.1.le, hz'.2.le⟩)
  obtain ⟨c, hc, hcx⟩ := Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
  exact ⟨c, hc, hcx⟩

/-- An interval in `J` is a neighbourhood of a point if it has points on both sides of it, except
where the point is an end of `J`. -/
theorem mem_nhdsWithin_of_ordConnected (hK : K.OrdConnected) (hy : y ∈ K)
    (h₀ : IsLeast J y ∨ ∃ c ∈ K, c < y) (h₁ : IsGreatest J y ∨ ∃ c ∈ K, y < c) : K ∈ 𝓝[J] y := by
  have h₂ : ∀ᶠ z in 𝓝[J] y, ∃ c ∈ K, c ≤ z := by
    rcases h₀ with h | ⟨c, hc, hcy⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz using ⟨y, hy, h.2 hz⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hcy)] with z hz using ⟨c, hc, hz.le⟩
  have h₃ : ∀ᶠ z in 𝓝[J] y, ∃ c ∈ K, z ≤ c := by
    rcases h₁ with h | ⟨c, hc, hcy⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz using ⟨y, hy, h.2 hz⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hcy)] with z hz using ⟨c, hc, hz.le⟩
  filter_upwards [h₂, h₃] with z ⟨c, hc, hcz⟩ ⟨d, hd, hzd⟩ using hK.out hc hd ⟨hcz, hzd⟩

/-- A basic interval is a neighbourhood of its points. -/
theorem IsBasic.mem_nhdsWithin (hI : IsBasic J I) (hx : x ∈ I) : I ∈ 𝓝[J] x := by
  obtain ⟨O, hO, hIO⟩ := hI.2.2.2.1
  rw [hIO] at hx ⊢
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hx.1)) self_mem_nhdsWithin

/-- An increasing continuous map of a basic interval to the interval `J` that fixes the ends of `J`
is open. -/
theorem nhdsWithin_le_map (hJ : J.OrdConnected) (hI : IsBasic J I) {g : ℝ → ℝ}
    (hg : ContinuousOn g I) (hm : StrictMonoOn g I)
    (hfix : ∀ x ∈ I, IsLeast J x ∨ IsGreatest J x → g x = x) (hx : x ∈ I) :
    𝓝[J] (g x) ≤ map g (𝓝[J] x) := fun N hN => by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hN (hI.mem_nhdsWithin hx))
  set K := Metric.ball x ε ∩ J
  have hK : K ∈ 𝓝[J] x := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε))
    self_mem_nhdsWithin
  have hxK : x ∈ K := ⟨Metric.mem_ball_self hε, hI.1 hx⟩
  have hKc : K.OrdConnected := by
    rw [show K = Ioo (x - ε) (x + ε) ∩ J from congrArg (· ∩ J) (Real.ball_eq_Ioo x ε)]
    exact ordConnected_Ioo.inter hJ
  have hKI : K ⊆ I := fun z hz => (h hz).2
  refine mem_of_superset (mem_nhdsWithin_of_ordConnected
    (hKc.isPreconnected.image g (hg.mono hKI)).ordConnected (mem_image_of_mem g hxK) ?_ ?_)
    (image_subset_iff.2 fun z hz => (h hz).1)
  · refine (isLeast_or_exists_lt hJ (hI.1 hx) hK).imp (fun h' => ?_) fun ⟨c, hc, hcx⟩ =>
      ⟨g c, mem_image_of_mem g hc, hm (hKI hc) hx hcx⟩
    rwa [hfix x hx (.inl h')]
  · refine (isGreatest_or_exists_lt hJ (hI.1 hx) hK).imp (fun h' => ?_) fun ⟨c, hc, hcx⟩ =>
      ⟨g c, mem_image_of_mem g hc, hm hx (hKI hc) hcx⟩
    rwa [hfix x hx (.inr h')]

/-- The members of a bounded connected set of real numbers, by its ends. -/
theorem mem_iff_of_isConnected {L : Set ℝ} (hL : IsConnected L) (hb : BddBelow L)
    (ha : BddAbove L) : y ∈ L ↔
      (sInf L < y ∧ y < sSup L) ∨ (y = sInf L ∧ sInf L ∈ L) ∨ (y = sSup L ∧ sSup L ∈ L) := by
  refine ⟨fun hy => ?_, ?_⟩
  · have h := subset_Icc_csInf_csSup hb ha hy
    rcases h.1.eq_or_lt with h0 | h0
    · exact .inr (.inl ⟨h0.symm, h0 ▸ hy⟩)
    rcases h.2.eq_or_lt with h1 | h1
    · exact .inr (.inr ⟨h1, h1 ▸ hy⟩)
    exact .inl ⟨h0, h1⟩
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    exacts [hL.Ioo_csInf_csSup_subset hb ha h, h, h]

/-- Two bounded connected sets that contain the same of their ends correspond under an increasing
affine bijection. -/
theorem exists_affine {L L' : Set ℝ} (hL : IsConnected L) (hb : BddBelow L) (ha : BddAbove L)
    (hL' : IsConnected L') (hb' : BddBelow L') (ha' : BddAbove L') (h : sInf L < sSup L)
    (h' : sInf L' < sSup L') (h₀ : sInf L ∈ L ↔ sInf L' ∈ L') (h₁ : sSup L ∈ L ↔ sSup L' ∈ L') :
    ∃ m c : ℝ, 0 < m ∧ m * sInf L + c = sInf L' ∧ m * sSup L + c = sSup L' ∧
      ∀ y, m * y + c ∈ L' ↔ y ∈ L := by
  set a := sInf L
  set b := sSup L
  set a' := sInf L'
  set b' := sSup L'
  have hm : 0 < (b' - a') / (b - a) := div_pos (sub_pos.2 h') (sub_pos.2 h)
  have hba : b - a ≠ 0 := (sub_pos.2 h).ne'
  set m := (b' - a') / (b - a)
  obtain ⟨c, e₀⟩ : ∃ c, m * a + c = a' := ⟨a' - m * a, by ring⟩
  have e₁ : m * b + c = b' := by
    have : m * (b - a) = b' - a' := div_mul_cancel₀ _ hba
    linarith
  have hA : StrictMono fun y => m * y + c := fun y z hyz =>
    (add_lt_add_iff_right c).2 (mul_lt_mul_of_pos_left hyz hm)
  refine ⟨m, c, hm, e₀, e₁, fun y => ?_⟩
  rw [mem_iff_of_isConnected hL hb ha, mem_iff_of_isConnected hL' hb' ha', ← h₀, ← h₁]
  change (a' < _ ∧ _ < b') ∨ (_ = a' ∧ _) ∨ (_ = b' ∧ _) ↔ _
  rw [← e₀, ← e₁, hA.lt_iff_lt, hA.lt_iff_lt, hA.injective.eq_iff, hA.injective.eq_iff]

/-- The image of a set under the arc tangent contains its infimum exactly when the set has a least
element. -/
theorem sInf_arctan_mem_iff : sInf (Real.arctan '' I) ∈ Real.arctan '' I ↔ ∃ x, IsLeast I x := by
  have hb : BddBelow (Real.arctan '' I) :=
    ⟨-(Real.pi / 2), forall_mem_image.2 fun x _ => (Real.neg_pi_div_two_lt_arctan x).le⟩
  refine ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hx, fun y hy => ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · exact Real.arctan_le_arctan_iff.1 (hx'.trans_le (csInf_le hb (mem_image_of_mem _ hy)))
  · exact (Real.arctan_mono.map_isLeast hx).csInf_mem

/-- The image of a set under the arc tangent contains its supremum exactly when the set has a
greatest element. -/
theorem sSup_arctan_mem_iff : sSup (Real.arctan '' I) ∈ Real.arctan '' I ↔ ∃ x, IsGreatest I x := by
  have hb : BddAbove (Real.arctan '' I) :=
    ⟨Real.pi / 2, forall_mem_image.2 fun x _ => (Real.arctan_lt_pi_div_two x).le⟩
  refine ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hx, fun y hy => ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · exact Real.arctan_le_arctan_iff.1 ((le_csSup hb (mem_image_of_mem _ hy)).trans_eq hx'.symm)
  · exact (Real.arctan_mono.map_isGreatest hx).csSup_mem

/-- A basic interval and a larger one that contains the same ends of `J` correspond, in the
coordinate `arctan`, under an increasing affine map that fixes these ends. -/
theorem exists_stretch (hJ : J.OrdConnected) (hI : IsBasic J I) (hI' : IsBasic J I') (h : I ⊆ I')
    (hend : ∀ x ∈ I', IsLeast J x ∨ IsGreatest J x → x ∈ I) :
    ∃ m c : ℝ, 0 < m ∧ (∀ y, m * y + c ∈ Real.arctan '' I' ↔ y ∈ Real.arctan '' I) ∧
      ∀ x ∈ I, IsLeast J x ∨ IsGreatest J x → m * Real.arctan x + c = Real.arctan x := by
  have hconn : ∀ {K}, IsBasic J K → IsConnected (Real.arctan '' K) := fun hK =>
    ⟨hK.2.1.image _, hK.2.2.1.isPreconnected.image _ Real.continuous_arctan.continuousOn⟩
  have hb : ∀ K, BddBelow (Real.arctan '' K) := fun K =>
    ⟨-(Real.pi / 2), forall_mem_image.2 fun x _ => (Real.neg_pi_div_two_lt_arctan x).le⟩
  have ha : ∀ K, BddAbove (Real.arctan '' K) := fun K =>
    ⟨Real.pi / 2, forall_mem_image.2 fun x _ => (Real.arctan_lt_pi_div_two x).le⟩
  have hlt : ∀ K, IsBasic J K → sInf (Real.arctan '' K) < sSup (Real.arctan '' K) := fun K hK => by
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      (not_subsingleton_iff.1 fun h' => hK.2.2.2.2 h'.isCompact).exists_lt
    exact ((csInf_le (hb K) (mem_image_of_mem _ hx)).trans_lt (Real.arctan_strictMono hxy)).trans_le
      (le_csSup (ha K) (mem_image_of_mem _ hy))
  have hleast : ∀ {K}, IsBasic J K → ∀ {x}, IsLeast K x → IsLeast J x := fun hK x hx =>
    (isLeast_or_exists_lt hJ (hK.1 hx.1) (hK.mem_nhdsWithin hx.1)).resolve_right
      fun ⟨c, hc, hcx⟩ => hcx.not_ge (hx.2 hc)
  have hgreatest : ∀ {K}, IsBasic J K → ∀ {x}, IsGreatest K x → IsGreatest J x := fun hK x hx =>
    (isGreatest_or_exists_lt hJ (hK.1 hx.1) (hK.mem_nhdsWithin hx.1)).resolve_right
      fun ⟨c, hc, hcx⟩ => hcx.not_ge (hx.2 hc)
  obtain ⟨m, c, hm, e₀, e₁, hA⟩ := exists_affine (hconn hI) (hb I) (ha I) (hconn hI') (hb I')
    (ha I') (hlt I hI) (hlt I' hI')
    (by
      rw [sInf_arctan_mem_iff, sInf_arctan_mem_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, h hx.1, fun y hy => (hleast hI hx).2 (hI'.1 hy)⟩,
        fun ⟨x, hx⟩ => ⟨x, hend x hx.1 (.inl (hleast hI' hx)), fun y hy => hx.2 (h hy)⟩⟩)
    (by
      rw [sSup_arctan_mem_iff, sSup_arctan_mem_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, h hx.1, fun y hy => (hgreatest hI hx).2 (hI'.1 hy)⟩,
        fun ⟨x, hx⟩ => ⟨x, hend x hx.1 (.inr (hgreatest hI' hx)), fun y hy => hx.2 (h hy)⟩⟩)
  refine ⟨m, c, hm, hA, fun x hx => ?_⟩
  rintro (hx' | hx')
  · have key : ∀ {K}, K ⊆ J → x ∈ K → sInf (Real.arctan '' K) = Real.arctan x := fun hK hxK =>
      (Real.arctan_mono.map_isLeast ⟨hxK, fun y hy => hx'.2 (hK hy)⟩).csInf_eq
    rwa [key hI.1 hx, key hI'.1 (h hx)] at e₀
  · have key : ∀ {K}, K ⊆ J → x ∈ K → sSup (Real.arctan '' K) = Real.arctan x := fun hK hxK =>
      (Real.arctan_mono.map_isGreatest ⟨hxK, fun y hy => hx'.2 (hK hy)⟩).csSup_eq
    rwa [key hI.1 hx, key hI'.1 (h hx)] at e₁

/-- In a disc-like subset the neighbourhoods of a point are those in `J`. -/
theorem IsDiscLike.nhdsWithin_eq (hU : IsDiscLike J U) (hx : x ∈ U) : 𝓝[U] x = 𝓝[J] x := by
  refine le_antisymm (nhdsWithin_mono _ hU.subset) (nhdsWithin_le_iff.2 ?_)
  obtain ⟨k, I, hI, -, rfl⟩ := hU
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_of_superset ((hI i).mem_nhdsWithin hi) (subset_iUnion I i)

/-- The inclusion of a basic interval in a larger one that contains the same ends of `J` is
stretched to an increasing bijection, through increasing maps that fix these ends. -/
theorem exists_stretching (hJ : J.OrdConnected) (hI : IsBasic J I) (hI' : IsBasic J I')
    (h : I ⊆ I') (hend : ∀ x ∈ I', IsLeast J x ∨ IsGreatest J x → x ∈ I) :
    ∃ G : unitInterval × ℝ → ℝ, ContinuousOn G (univ ×ˢ I) ∧ (∀ x ∈ I, G (0, x) = x) ∧
      (∀ t, StrictMonoOn (fun x => G (t, x)) I) ∧ (∀ t, MapsTo (fun x => G (t, x)) I I') ∧
      (∀ t, ∀ x ∈ I, IsLeast J x ∨ IsGreatest J x → G (t, x) = x) ∧
      SurjOn (fun x => G (1, x)) I I' := by
  obtain ⟨m, c, hm, hA, hfix⟩ := exists_stretch hJ hI hI' h hend
  -- the isotopy in the coordinate `arctan`
  let w : unitInterval × ℝ → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * Real.arctan p.2 + p.1 * (m * Real.arctan p.2 + c)
  have hw : Continuous w := by
    have := Real.continuous_arctan
    simp only [w]
    fun_prop
  have hmem : ∀ t, ∀ x ∈ I, ∃ y ∈ I', Real.arctan y = w (t, x) := fun t x hx =>
    (hI'.2.2.1.isPreconnected.image _ Real.continuous_arctan.continuousOn).ordConnected.convex
      (mem_image_of_mem _ (h hx)) ((hA _).2 (mem_image_of_mem _ hx)) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _)
  have hIoo : ∀ t, ∀ x ∈ I, w (t, x) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t x hx => by
    obtain ⟨y, -, hy⟩ := hmem t x hx
    exact hy ▸ ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  refine ⟨fun p => Real.tan (w p), Real.continuousOn_tan_Ioo.comp hw.continuousOn
    fun p hp => hIoo p.1 p.2 hp.2, fun x _ => by simp [w, Real.tan_arctan],
    fun t x hx y hy hxy => Real.strictMonoOn_tan (hIoo t x hx) (hIoo t y hy) ?_, fun t x hx => ?_,
    fun t x hx hx' => ?_, fun y hy => ?_⟩
  · have h1 := Real.arctan_strictMono hxy
    have h2 := mul_lt_mul_of_pos_left h1 hm
    simp only [w]
    rcases t.2.2.eq_or_lt with ht | ht
    · rw [ht]
      linarith
    · have h3 := mul_lt_mul_of_pos_left h1 (sub_pos.2 ht)
      have h4 := mul_le_mul_of_nonneg_left h2.le t.2.1
      linarith
  · obtain ⟨y, hy, hy'⟩ := hmem t x hx
    change Real.tan (w (t, x)) ∈ I'
    rwa [← hy', Real.tan_arctan]
  · simp only [w]
    rw [hfix x hx hx', ← add_mul, sub_add_cancel, one_mul, Real.tan_arctan]
  · obtain ⟨x, hx, hxy⟩ := (hA ((Real.arctan y - c) / m)).1 (by
      rw [mul_div_cancel₀ _ hm.ne', sub_add_cancel]
      exact mem_image_of_mem _ hy)
    refine ⟨x, hx, ?_⟩
    simp only [w, hxy, mul_div_cancel₀ _ hm.ne', sub_add_cancel]
    simp [Real.tan_arctan]

/-- An isotopy equivalence deforms to a homeomorphism through open embeddings. -/
theorem IsIsotopyEquivalence.exists_isotopy (hJ : J.OrdConnected)
    (h : IsIsotopyEquivalence J U V) :
    ∃ H : C(unitInterval × U, V), (∀ x, H (0, x) = Set.inclusion h.subset x) ∧
      (∀ t, IsOpenEmbedding fun x => H (t, x)) ∧ Function.Surjective fun x => H (1, x) := by
  have hUd := h.isDiscLike_left
  have hVd := h.isDiscLike_right
  obtain ⟨k, I, I', hI, hd, hU, hV⟩ := id h
  choose G hGc hG₀ hGm hGI hGf hG₁ using fun i => exists_stretching hJ (hI i).1 (hI i).2.1
    (hI i).2.2.1 (hI i).2.2.2
  have hex : ∀ x : U, ∃ i, (x : ℝ) ∈ I i := fun x => mem_iUnion.1 (hU.subset x.2)
  choose i hi using hex
  have hi' : ∀ {x : U} {j}, (x : ℝ) ∈ I j → i x = j := fun {x j} hx => by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ((hI _).2.2.1 (hi x)) ((hI _).2.2.1 hx)
  have hio : ∀ x : U, ∀ᶠ y in 𝓝 x, i y = i x := fun x => by
    filter_upwards [preimage_coe_mem_nhds_subtype.2 ((hUd.nhdsWithin_eq x.2).symm ▸
      (hI (i x)).1.mem_nhdsWithin (hi x))] with y hy using hi' hy
  let H : C(unitInterval × U, V) :=
    { toFun := fun p => ⟨G (i p.2) (p.1, p.2), hV.superset (mem_iUnion.2 ⟨_, hGI _ _ (hi p.2)⟩)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
        have hp : ∀ᶠ q in 𝓝 p, i q.2 = i p.2 := continuous_snd.continuousAt.eventually (hio p.2)
        refine ((hGc (i p.2) (p.1, p.2) ⟨trivial, hi p.2⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto (f := fun q : unitInterval × U =>
            (q.1, (q.2 : ℝ))) (by fun_prop) p, ?_⟩)).congr' ?_
        · filter_upwards [hp] with q hq using ⟨trivial, hq ▸ hi q.2⟩
        · filter_upwards [hp] with q hq
          rw [hq]
          rfl }
  refine ⟨H, fun x => Subtype.ext (hG₀ _ _ (hi x)), fun t =>
    .of_continuous_injective_isOpenMap (by fun_prop) (fun x y hxy => ?_) (.of_nhds_le fun x => ?_),
    fun y => ?_⟩
  · have h' : G (i x) (t, x) = G (i y) (t, y) := congrArg Subtype.val hxy
    have hij : i x = i y := by
      by_contra hne
      refine Set.disjoint_left.1 (hd hne) (hGI _ t (hi x)) ?_
      change G (i x) (t, x) ∈ _
      exact h' ▸ hGI (i y) t (hi y)
    rw [hij] at h'
    exact Subtype.ext ((hGm (i y) t).injOn (hij ▸ hi x) (hi y) h')
  · refine (Filter.map_le_map_iff Subtype.val_injective).1 ?_
    rw [map_nhds_subtype_val, Filter.map_map, hVd.nhdsWithin_eq (Subtype.mem _)]
    have hx : (Subtype.val ∘ fun x => H (t, x)) =ᶠ[𝓝 x]
        (fun z => G (i x) (t, z)) ∘ Subtype.val := by
      filter_upwards [hio x] with y hy using congrArg (fun j => G j (t, y)) hy
    rw [Filter.map_congr hx, ← Filter.map_map, map_nhds_subtype_val, hUd.nhdsWithin_eq x.2]
    exact nhdsWithin_le_map hJ (hI _).1 (g := fun z => G (i x) (t, z)) ((hGc (i x)).comp
      (by fun_prop) fun z hz => ⟨trivial, hz⟩) (hGm _ t) (hGf _ t) (hi x)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hV.subset y.2)
    obtain ⟨x, hx, hxy⟩ := hG₁ j hj
    refine ⟨⟨x, hU.superset (mem_iUnion.2 ⟨j, hx⟩)⟩, Subtype.ext ?_⟩
    change G (i _) (1, x) = y
    rwa [hi' hx]

/-- A continuous injection of a neighbourhood in the interval `J` to `J` carries only ends of `J` to
ends of `J`. -/
theorem isLeast_or_isGreatest_of_injective (hJ : J.OrdConnected) (hU : IsDiscLike J U) {f : U → ℝ}
    (hf : Continuous f) (hf' : Function.Injective f) (hfJ : ∀ x, f x ∈ J) {y : U}
    (hy : IsLeast J (f y) ∨ IsGreatest J (f y)) : IsLeast J y ∨ IsGreatest J (y : ℝ) := by
  by_contra! h
  obtain ⟨k, I, hI, -, rfl⟩ := hU
  obtain ⟨i, hi⟩ := mem_iUnion.1 y.2
  obtain ⟨a, ha, hay⟩ := (isLeast_or_exists_lt hJ ((hI i).1 hi)
    ((hI i).mem_nhdsWithin hi)).resolve_left h.1
  obtain ⟨b, hb, hyb⟩ := (isGreatest_or_exists_lt hJ ((hI i).1 hi)
    ((hI i).mem_nhdsWithin hi)).resolve_left h.2
  have hab := (hay.trans hyb).le
  have hsub : Icc a b ⊆ ⋃ i, I i := ((hI i).2.2.1.out ha hb).trans (subset_iUnion I i)
  let g : ℝ → ℝ := fun z => f (Set.inclusion hsub (projIcc a b hab z))
  have hg : ∀ z (hz : z ∈ Icc a b), g z = f ⟨z, hsub hz⟩ := fun z hz =>
    congrArg (fun y => f (Set.inclusion hsub y)) (projIcc_of_mem hab hz)
  have hgi : InjOn g (Icc a b) := fun z hz z' hz' h => by
    rw [hg z hz, hg z' hz'] at h
    exact congrArg Subtype.val (hf' h)
  have hgc : Continuous g := hf.comp ((continuous_inclusion hsub).comp continuous_projIcc)
  have ha' := left_mem_Icc.2 hab
  have hb' := right_mem_Icc.2 hab
  have hy' : (y : ℝ) ∈ Icc a b := ⟨hay.le, hyb.le⟩
  have hgJ : ∀ z, g z ∈ J := fun z => hfJ _
  rw [← hg y hy'] at hy
  rcases hgc.continuousOn.strictMonoOn_of_injOn_Icc' hab hgi with hm | hm <;> rcases hy with hy | hy
  exacts [(hm ha' hy' hay).not_ge (hy.2 (hgJ a)), (hm hy' hb' hyb).not_ge (hy.2 (hgJ b)),
    (hm hy' hb' hyb).not_ge (hy.2 (hgJ b)), (hm ha' hy' hay).not_ge (hy.2 (hgJ a))]

/-- An inclusion that deforms to a homeomorphism through open embeddings is an isotopy
equivalence. -/
theorem isIsotopyEquivalence_of_isotopy (hJ : J.OrdConnected) (hU : IsDiscLike J U)
    (hV : IsDiscLike J V) (h : U ⊆ V) (H : C(unitInterval × U, V))
    (h₀ : ∀ x, H (0, x) = Set.inclusion h x) (hH : ∀ t, IsOpenEmbedding fun x => H (t, x))
    (hs : Function.Surjective fun x => H (1, x)) : IsIsotopyEquivalence J U V := by
  obtain ⟨k, I', hI', hd, hVI⟩ := id hV
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1
    (isHomeomorph_iff_isEmbedding_surjective.2 ⟨(hH 1).isEmbedding, hs⟩)
  have he' : ∀ x, e x = H (1, x) := fun x => congrFun he x
  have hsub : ∀ i, I' i ⊆ V := fun i => (subset_iUnion I' i).trans hVI.superset
  let I : Fin k → Set ℝ := fun i => Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' I' i))
  have hII' : ∀ i, I i ⊆ I' i := by
    rintro i _ ⟨x, hx, rfl⟩
    refine subset_of_isPreconnected_of_subset_iUnion (J := J) (fun l => (hI' l).2.2.2.1) hd
      (isPreconnected_range (f := fun t => (H (t, x) : ℝ)) (by fun_prop))
      ((range_subset_iff.2 fun t => (H (t, x)).2).trans hVI.subset) ⟨1, rfl⟩ ?_ ⟨0, ?_⟩
    · change (H (1, x) : ℝ) ∈ I' i
      rw [← he' x]
      exact hx
    · exact congrArg Subtype.val (h₀ x)
  have hIU : ∀ i, I i ⊆ U := fun i => image_subset_iff.2 fun x _ => x.2
  have hcomp : ∀ i, Subtype.val '' (Subtype.val ⁻¹' I' i : Set V) = I' i := fun i =>
    (Subtype.image_preimage_coe V (I' i)).trans (inter_eq_right.2 (hsub i))
  have hopen : ∀ i, ∀ x ∈ I i, I i ∈ 𝓝[J] x := by
    rintro i _ ⟨x, hx, rfl⟩
    have h1 : (Subtype.val ⁻¹' I' i : Set V) ∈ 𝓝 (e x) := preimage_coe_mem_nhds_subtype.2
      ((hV.nhdsWithin_eq (e x).2).symm ▸ (hI' i).mem_nhdsWithin hx)
    rw [← hU.nhdsWithin_eq x.2, nhdsWithin_eq_map_subtype_coe x.2]
    exact image_mem_map (e.continuous.continuousAt h1)
  have hbasic : ∀ i, IsBasic J (I i) := fun i => by
    refine ⟨(hIU i).trans hU.subset, ?_, ?_, ?_, fun hc => (hI' i).2.2.2.2 ?_⟩
    · obtain ⟨x, hx⟩ := (hI' i).2.1
      exact ⟨_, e.symm ⟨x, hsub i hx⟩, by simpa using hx, rfl⟩
    · have h1 : IsPreconnected (Subtype.val ⁻¹' I' i : Set V) :=
        IsInducing.subtypeVal.isPreconnected_image.1
          ((hcomp i).symm ▸ (hI' i).2.2.1.isPreconnected)
      exact ((e.isPreconnected_preimage.2 h1).image _
        continuous_subtype_val.continuousOn).ordConnected
    · obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (isOpen_iff_mem_nhds.2 fun x hx =>
        preimage_coe_mem_nhds_subtype.2 (hopen i x hx) : IsOpen (Subtype.val ⁻¹' I i : Set J))
      refine ⟨O, hO, ?_⟩
      rw [inter_comm, ← Subtype.image_preimage_coe, hO', Subtype.image_preimage_coe]
      exact (inter_eq_right.2 ((hIU i).trans hU.subset)).symm
    · rw [← hcomp i]
      exact (e.isCompact_preimage.1 (Subtype.isCompact_iff.2 hc)).image continuous_subtype_val
  refine ⟨k, I, I', fun i => ⟨hbasic i, hI' i, hII' i, fun x hx hx' => ?_⟩, hd, ?_, hVI⟩
  · obtain ⟨y, hy⟩ := e.surjective ⟨x, hsub i hx⟩
    have hyI : (y : ℝ) ∈ I i := ⟨y, by simpa [hy] using hx, rfl⟩
    have hyx : (e y : ℝ) = x := congrArg Subtype.val hy
    have hends := isLeast_or_isGreatest_of_injective hJ hU (f := fun x => (e x : ℝ))
      (continuous_subtype_val.comp e.continuous) (Subtype.val_injective.comp e.injective)
      (fun x => hV.subset (e x).2) (y := y) (hyx ▸ hx')
    -- a basic interval does not contain both ends of `J`
    have hnot : ∀ {a b : ℝ}, a ∈ I' i → b ∈ I' i → IsLeast J a → IsGreatest J b → False :=
      fun {a b} ha hb ha' hb' => (hI' i).2.2.2.2 (by
        rw [subset_antisymm (fun z hz => ⟨ha'.2 ((hI' i).1 hz), hb'.2 ((hI' i).1 hz)⟩)
          ((hI' i).2.2.1.out ha hb)]
        exact isCompact_Icc)
    rcases hx' with hx' | hx' <;> rcases hends with h' | h'
    exacts [hx'.unique h' ▸ hyI, (hnot hx (hII' i hyI) hx' h').elim,
      (hnot (hII' i hyI) hx h' hx').elim, hx'.unique h' ▸ hyI]
  · refine subset_antisymm (fun x hx => ?_) (iUnion_subset hIU)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hVI.subset (e ⟨x, hx⟩).2)
    exact mem_iUnion.2 ⟨i, ⟨x, hx⟩, hi, rfl⟩

/-- **The isotopy equivalences are the inclusions that are isotopic to a homeomorphism**: a
deformation through open embeddings leads from the inclusion of `U` in `V` to a surjective one. -/
theorem isIsotopyEquivalence_iff_exists_isotopy (hJ : J.OrdConnected) (hU : IsDiscLike J U)
    (hV : IsDiscLike J V) (h : U ⊆ V) :
    IsIsotopyEquivalence J U V ↔
      ∃ H : C(unitInterval × U, V), (∀ x, H (0, x) = Set.inclusion h x) ∧
        (∀ t, IsOpenEmbedding fun x => H (t, x)) ∧ Function.Surjective fun x => H (1, x) :=
  ⟨fun h' => h'.exists_isotopy hJ, fun ⟨H, h₀, hH, hs⟩ =>
    isIsotopyEquivalence_of_isotopy hJ hU hV h H h₀ hH hs⟩

/-- **The locally constant maps** on the disks in an interval are those that carry every inclusion
isotopic to a homeomorphism to an invertible edge. -/
theorem isLocallyConstant_iff_forall_isotopy (hJ : J.OrdConnected) {W : SSet.{u + 1}}
    (T : (IntervalOp.{u} J).1 ⟶ W) :
    IsLocallyConstant J T ↔ ∀ (U V : Set ℝ) (hU : IsDiscLike J U) (hV : IsDiscLike J V) (h : U ⊆ V),
      (∃ H : C(unitInterval × U, V), (∀ x, H (0, x) = Set.inclusion h x) ∧
        (∀ t, IsOpenEmbedding fun x => H (t, x)) ∧ Function.Surjective fun x => H (1, x)) →
      IsInvertibleEdge ((inclEdge hU hV h).map T) :=
  ⟨fun hT U V hU hV h h' => hT U V ((isIsotopyEquivalence_iff_exists_isotopy hJ hU hV h).2 h'),
    fun hT U V h => hT U V _ _ _ (h.exists_isotopy hJ)⟩

end FactorizationHomology.IntervalOp
