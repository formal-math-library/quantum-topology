import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact

/-!
# A member with a saddle form in a box

In coordinates `(p, q)` let `F` be concave in `p` and strictly convex in `q`, with a critical
point in an open set `dom` of points whose row times `p`, untimed times `t` and value lie in an
open box, and which is proper over the box.  Near each end of an untimed direction there are cuts,
at which slices have no local minimum.  Then over rows with the slice bounded below above the
lower end of the window the untimed times avoid their cuts and the minimum along `q` lies in the
member.  So the points least along `q` above a higher level form a connected set, and so does the
member below a height over a convex set of such rows.

## Main definitions

* `CobordismGeneral.BoxMember`: the hypotheses.

## Main results

* `CobordismGeneral.strictConvexOn_of_tangent`: strict convexity from tangents.
* `CobordismGeneral.eventually_exists_isMinOn`: a least point along `q` persists.
* `CobordismGeneral.BoxMember.notMem_untimed`: above the level the untimed times avoid the cuts.
* `CobordismGeneral.BoxMember.exists_min_mem`: above the level the minimum lies in the member.
* `CobordismGeneral.BoxMember.isPreconnected_fold`: the minima above a level are connected.
* `CobordismGeneral.BoxMember.isPreconnected_below`: the member below a height is connected.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace CobordismGeneral

/-- A function strictly above its tangents is strictly convex. -/
theorem strictConvexOn_of_tangent {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (D : E → E →ₗ[ℝ] ℝ) (h : ∀ x y, y ≠ x → f x + D x (y - x) < f y) :
    StrictConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ hne s r hs hr hsr ↦ ?_⟩
  set z := s • x + r • y
  obtain rfl : s = 1 - r := by linarith
  have hxz : x - z = r • (x - y) := by simp only [z]; module
  have hyz : y - z = (-(1 - r)) • (x - y) := by simp only [z]; module
  have h₁ := h z x (sub_ne_zero.1 (by rw [hxz]; exact smul_ne_zero hr.ne' (sub_ne_zero.2 hne)))
  have h₂ := h z y (sub_ne_zero.1 (by
    rw [hyz]; exact smul_ne_zero (neg_ne_zero.2 hs.ne') (sub_ne_zero.2 hne)))
  rw [hxz, map_smul, smul_eq_mul] at h₁
  rw [hyz, map_smul, smul_eq_mul] at h₂
  have h' := add_lt_add (mul_lt_mul_of_pos_left h₁ hs) (mul_lt_mul_of_pos_left h₂ hr)
  have he : (1 - r) * (f z + r * D z (x - y)) + r * (f z + -(1 - r) * D z (x - y)) = f z := by
    ring
  rw [he] at h'
  simpa [smul_eq_mul] using h'

/-- **A least point of a strictly convex slice persists**, near where it was. -/
theorem eventually_exists_isMinOn {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [ProperSpace Y] {G : X × Y → ℝ} (hG : Continuous G)
    (hconv : ∀ x, StrictConvexOn ℝ univ fun y ↦ G (x, y)) {x₀ : X} {y₀ : Y}
    (hmin : ∀ y, G (x₀, y₀) ≤ G (x₀, y)) {V : Set (X × Y)} (hV : V ∈ 𝓝 (x₀, y₀)) :
    ∀ᶠ x in 𝓝 x₀, ∃ y, (x, y) ∈ V ∧ ∀ y', G (x, y) ≤ G (x, y') := by
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 hW
  have hstrict : ∀ y ∈ sphere y₀ ρ, G (x₀, y₀) < G (x₀, y) := fun y hy ↦ by
    refine (hmin y).lt_of_ne fun e ↦ hρ.ne ?_
    have := (hconv x₀).eq_of_isMinOn (x := y) (y := y₀)
      (isMinOn_iff.2 fun z _ ↦ (e ▸ hmin z : G (x₀, y) ≤ G (x₀, z)))
      (isMinOn_iff.2 fun z _ ↦ hmin z) trivial trivial
    simpa [this] using hy
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ sphere y₀ ρ, G (x, y₀) < G (x, y) :=
    (isCompact_sphere y₀ ρ).eventually_forall_of_forall_eventually fun y hy ↦
      (hG.comp (continuous_fst.prodMk continuous_const)).continuousAt.eventually_lt
        hG.continuousAt (hstrict y hy)
  filter_upwards [hev, hU] with x hx hxU
  obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall y₀ ρ).exists_isMinOn
    ⟨y₀, mem_closedBall_self hρ.le⟩ (hG.comp (Continuous.prodMk_right x)).continuousOn
  refine ⟨y, hUW (mk_mem_prod hxU (hball hy)), fun y' ↦ ?_⟩
  have hb : y ∈ ball y₀ ρ := mem_ball.2 ((mem_closedBall.1 hy).lt_of_ne fun e ↦
    (hx y (mem_sphere.2 e)).not_ge (hymin (mem_closedBall_self hρ.le)))
  exact IsMinOn.of_isLocalMin_of_convex_univ
    (hymin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall))
    (hconv x).convexOn y' 

/-- A compact set is connected when an injective continuous image of it is. -/
theorem isPreconnected_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {S : Set X} {f : X → Y} (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : InjOn f S)
    (h : IsPreconnected (f '' S)) : IsPreconnected S := by
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hsub hne hne' ↦ ?_
  have hcl : ∀ {T : Set X}, IsClosed T → IsClosed (f '' (S ∩ T)) := fun hT ↦
    ((hS.inter_right hT).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  obtain ⟨y, -, ⟨x, hx, rfl⟩, x', hx', he⟩ := isPreconnected_closed_iff.1 h _ _ (hcl ht) (hcl ht')
    (image_subset_iff.2 fun x hx ↦ (hsub hx).imp (fun h ↦ mem_image_of_mem f ⟨hx, h⟩)
      fun h ↦ mem_image_of_mem f ⟨hx, h⟩)
    (hne.elim fun _ hx ↦ ⟨_, mem_image_of_mem f hx.1, mem_image_of_mem f hx⟩)
    (hne'.elim fun _ hx ↦ ⟨_, mem_image_of_mem f hx.1, mem_image_of_mem f hx⟩)
  exact ⟨x, hx.1, hx.2, hinj hx'.1 hx.1 he ▸ hx'.2⟩

variable {k l : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A saddle function on coordinates, an open set of points over an open box, proper over it, a
saddle point in this set and cuts near the ends of the untimed directions where slices have no
local minimum. -/
structure BoxMember (F : (Fin k → ℝ) × Y → ℝ) (t : (Fin k → ℝ) × Y → Fin l → ℝ)
    (dom : Set ((Fin k → ℝ) × Y)) (lo hi : Fin k → ℝ) (tlo thi : Fin l → ℝ)
    (I : Fin l → Set ℝ) (a b : ℝ) (c : (Fin k → ℝ) × Y) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous F
  /-- It is strictly convex along `q`. -/
  strictConvex : ∀ p, StrictConvexOn ℝ univ fun q ↦ F (p, q)
  /-- It is concave along the rows. -/
  concave : ∀ q, ConcaveOn ℝ univ fun p ↦ F (p, q)
  /-- The member is open. -/
  isOpen : IsOpen dom
  /-- It lies over the box. -/
  mem_box : ∀ u ∈ dom, (∀ i, u.1 i ∈ Ioo (lo i) (hi i)) ∧
    (∀ j, t u j ∈ Ioo (tlo j) (thi j)) ∧ F u ∈ Ioo a b
  /-- It is proper over the box. -/
  isCompact_inter : ∀ (P : Set (Fin k → ℝ)) (T : Set (Fin l → ℝ)) (V : Set ℝ), IsCompact P →
    IsCompact T → IsCompact V → (∀ p ∈ P, ∀ i, p i ∈ Ioo (lo i) (hi i)) →
    (∀ x ∈ T, ∀ j, x j ∈ Ioo (tlo j) (thi j)) → V ⊆ Ioo a b →
    IsCompact {u | u ∈ dom ∧ u.1 ∈ P ∧ t u ∈ T ∧ F u ∈ V}
  /-- The centre is in the member. -/
  centre_mem : c ∈ dom
  /-- It is least along `q`. -/
  centre_min : ∀ q, F c ≤ F (c.1, q)
  /-- There are cuts near the left end of an untimed direction. -/
  untimed_left : ∀ j, I j ∈ 𝓝[>] tlo j
  /-- There are cuts near the right end of an untimed direction. -/
  untimed_right : ∀ j, I j ∈ 𝓝[<] thi j
  /-- At a cut of an untimed direction there is no local minimum of the slice. -/
  untimed_regular : ∀ u ∈ dom, ∀ j, t u j ∈ I j →
    (∀ᶠ v in 𝓝 u, v.1 = u.1 → (∀ j', j ≤ j' → t v j' = t u j') → F u ≤ F v) → False

namespace BoxMember

variable {F : (Fin k → ℝ) × Y → ℝ} {t : (Fin k → ℝ) × Y → Fin l → ℝ}
  {dom : Set ((Fin k → ℝ) × Y)} {lo hi : Fin k → ℝ} {tlo thi : Fin l → ℝ} {I : Fin l → Set ℝ}
  {a b : ℝ} {c : (Fin k → ℝ) × Y}

variable (h : BoxMember F t dom lo hi tlo thi I a b c)
include h

/-- Off its cuts an untimed time lies in a compact part of the open interval. -/
theorem exists_safe (j : Fin l) : ∃ e e', tlo j < e ∧ e' < thi j ∧
    ∀ x ∈ Ioo (tlo j) (thi j), x ∉ I j → x ∈ Icc e e' := by
  obtain ⟨e, he, heI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.untimed_left j)
  obtain ⟨e', he', heI'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h.untimed_right j)
  exact ⟨e, e', he, he', fun x hx hI ↦ ⟨not_lt.1 fun hlt ↦ hI (heI ⟨hx.1, hlt⟩),
    not_lt.1 fun hlt ↦ hI (heI' ⟨hlt, hx.2⟩)⟩⟩

/-- **Above the level the untimed times avoid their cuts**: at a cut the least value on the slice
through a point would be a forbidden local minimum. -/
theorem notMem_untimed {u : (Fin k → ℝ) × Y} (hu : u ∈ dom) {a' : ℝ} (ha' : a < a')
    (ha : ∀ q, a' ≤ F (u.1, q)) (j : Fin l) : t u j ∉ I j := by
  induction j using WellFoundedLT.induction generalizing u with
  | _ j ih =>
    intro hj
    obtain ⟨hub, hut, hua, hub'⟩ := h.mem_box u hu
    choose e e' he he' hsafe using h.exists_safe
    set T := univ.pi fun j' ↦ if j ≤ j' then {t u j'} else Icc (e j') (e' j')
    have hT : IsCompact T := isCompact_univ_pi fun j' ↦ by
      split_ifs
      exacts [isCompact_singleton, isCompact_Icc]
    set S := {v | v ∈ dom ∧ v.1 = u.1 ∧ (∀ j', j ≤ j' → t v j' = t u j') ∧ F v ≤ F u}
    have hS : IsCompact S := by
      have hC := h.isCompact_inter {u.1} T (Icc a' (F u)) isCompact_singleton hT isCompact_Icc
        (fun p hp ↦ hp ▸ hub) (fun x hx j' ↦ by
          have := hx j' trivial
          dsimp only at this
          split_ifs at this
          · exact (mem_singleton_iff.1 this) ▸ hut j'
          · exact ⟨(he j').trans_le this.1, this.2.trans_lt (he' j')⟩)
        fun x hx ↦ ⟨ha'.trans_le hx.1, hx.2.trans_lt hub'⟩
      convert hC using 1
      ext v
      refine ⟨fun ⟨hv, hv₁, hvt, hvF⟩ ↦ ⟨hv, hv₁, fun j' _ ↦ ?_, ?_, hvF⟩,
        fun ⟨hv, hv₁, hvT, hvV⟩ ↦ ⟨hv, hv₁, fun j' hj' ↦ ?_, hvV.2⟩⟩
      · beta_reduce
        split_ifs with hle
        · exact hvt j' hle
        · exact hsafe j' _ ((h.mem_box v hv).2.1 j')
            (ih j' (not_le.1 hle) hv (fun q ↦ hv₁ ▸ ha q))
      · exact Prod.eta v ▸ hv₁ ▸ ha v.2
      · simpa [hj'] using hvT j' trivial
    have hcont : ContinuousOn F S := h.continuous.continuousOn
    obtain ⟨v, ⟨hvd, hv₁, hvt, hvF⟩, hmin⟩ :=
      hS.exists_isMinOn ⟨u, hu, rfl, fun _ _ ↦ rfl, le_rfl⟩ hcont
    refine h.untimed_regular v hvd j (hvt j le_rfl ▸ hj) ?_
    filter_upwards [h.isOpen.mem_nhds hvd] with w hw hw₁ hwt
    rcases le_or_gt (F w) (F u) with hle | hlt
    · exact hmin ⟨hw, hw₁.trans hv₁, fun j' hj' ↦ (hwt j' hj').trans (hvt j' hj'), hle⟩
    · exact hvF.trans hlt.le

/-- The member below a height over compact rows above a level is compact. -/
theorem isCompact_below {P : Set (Fin k → ℝ)} (hP : IsCompact P)
    (hbox : ∀ p ∈ P, ∀ i, p i ∈ Ioo (lo i) (hi i)) {a' b' : ℝ} (ha' : a < a') (hb' : b' < b)
    (ha : ∀ p ∈ P, ∀ q, a' ≤ F (p, q)) :
    IsCompact {u | u ∈ dom ∧ u.1 ∈ P ∧ F u ≤ b'} := by
  choose e e' he he' hsafe using h.exists_safe
  have hC := h.isCompact_inter P (univ.pi fun j ↦ Icc (e j) (e' j)) (Icc a' b') hP
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) isCompact_Icc hbox
    (fun x hx j ↦ ⟨(he j).trans_le (hx j trivial).1, (hx j trivial).2.trans_lt (he' j)⟩)
    fun x hx ↦ ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩
  convert hC using 1
  ext u
  refine ⟨fun ⟨hu, hp, hF⟩ ↦ ⟨hu, hp, fun j _ ↦ ?_, ?_, hF⟩,
    fun ⟨hu, hp, _, hF⟩ ↦ ⟨hu, hp, hF.2⟩⟩
  · exact hsafe j _ ((h.mem_box u hu).2.1 j) (h.notMem_untimed hu ha' (ha _ hp) j)
  · exact Prod.eta u ▸ ha _ hp u.2

/-- Least points along `q` are unique. -/
theorem eq_of_min {p : Fin k → ℝ} {q q' : Y} (hq : ∀ x, F (p, q) ≤ F (p, x))
    (hq' : ∀ x, F (p, q') ≤ F (p, x)) : q = q' :=
  (h.strictConvex p).eq_of_isMinOn (isMinOn_iff.2 fun x _ ↦ hq x)
    (isMinOn_iff.2 fun x _ ↦ hq' x) trivial trivial

/-- Where the slice is bounded below, the segment to the centre has the same bound, up to the
central value. -/
theorem le_on_segment {p : Fin k → ℝ} {a' : ℝ} (ha : ∀ q, a' ≤ F (p, q)) {x : Fin k → ℝ}
    (hx : x ∈ segment ℝ c.1 p) (q : Y) : min a' (F c) ≤ F (x, q) :=
  (le_min ((min_le_right _ _).trans (h.centre_min q)) ((min_le_left _ _).trans (ha q))).trans
    ((h.concave q).min_le_of_mem_segment trivial trivial hx)

/-- The segment from the centre to rows in the box is in the box. -/
theorem mem_box_segment {p x : Fin k → ℝ} (hbox : ∀ i, p i ∈ Ioo (lo i) (hi i))
    (hx : x ∈ segment ℝ c.1 p) (i : Fin k) : x i ∈ Ioo (lo i) (hi i) :=
  (convex_pi (s := univ) fun i _ ↦ convex_Ioo (lo i) (hi i)).segment_subset
    (fun i _ ↦ (h.mem_box c h.centre_mem).1 i) (fun i _ ↦ hbox i) hx i trivial

section Proper

variable (hle : ∀ p, F (p, c.2) ≤ F c)
include hle

/-- The least points along `q` over a segment from the centre to rows above the level form a
compact set. -/
theorem isCompact_min_segment {p : Fin k → ℝ} (hbox : ∀ i, p i ∈ Ioo (lo i) (hi i)) {a' : ℝ}
    (ha' : a < a') (ha : ∀ q, a' ≤ F (p, q)) :
    IsCompact {u | u ∈ dom ∧ u.1 ∈ segment ℝ c.1 p ∧ ∀ q, F u ≤ F (u.1, q)} := by
  have hmin : a < min a' (F c) := lt_min ha' (h.mem_box c h.centre_mem).2.2.1
  have hseg : IsCompact (segment ℝ c.1 p) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hC := h.isCompact_below hseg (fun x hx ↦ h.mem_box_segment hbox hx) hmin
    (h.mem_box c h.centre_mem).2.2.2 fun x hx q ↦ h.le_on_segment ha hx q
  have hcl : IsClosed {u : (Fin k → ℝ) × Y | ∀ q, F u ≤ F (u.1, q)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun q ↦
      isClosed_le h.continuous (h.continuous.comp (continuous_fst.prodMk continuous_const))
  convert hC.inter_right hcl using 1
  ext u
  exact ⟨fun ⟨hu, hs, hm⟩ ↦ ⟨⟨hu, hs, (hm c.2).trans (hle u.1)⟩, hm⟩,
    fun ⟨⟨hu, hs, _⟩, hm⟩ ↦ ⟨hu, hs, hm⟩⟩

variable [ProperSpace Y]

/-- **Above the level the minimum along `q` lies in the member.** -/
theorem exists_min_mem {p : Fin k → ℝ} (hbox : ∀ i, p i ∈ Ioo (lo i) (hi i)) {a' : ℝ}
    (ha' : a < a') (ha : ∀ q, a' ≤ F (p, q)) :
    ∃ q, (p, q) ∈ dom ∧ ∀ q', F (p, q) ≤ F (p, q') := by
  set M := {u | u ∈ dom ∧ u.1 ∈ segment ℝ c.1 p ∧ ∀ q, F u ≤ F (u.1, q)}
  set L : Icc (0 : ℝ) 1 → Fin k → ℝ := fun s ↦ AffineMap.lineMap c.1 p (s : ℝ)
  have hL : Continuous L := AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hLs : ∀ s, L s ∈ segment ℝ c.1 p := fun s ↦
    segment_eq_image_lineMap ℝ c.1 p ▸ mem_image_of_mem _ s.2
  set A := L ⁻¹' (Prod.fst '' M)
  have hclosed : IsClosed A :=
    ((h.isCompact_min_segment hle hbox ha' ha).image continuous_fst).isClosed.preimage hL
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun s ⟨u, ⟨hu, _, hm⟩, hus⟩ ↦ by
    have hev := eventually_exists_isMinOn
      (G := fun z : Icc (0 : ℝ) 1 × Y ↦ F (L z.1, z.2))
      (h.continuous.comp ((hL.comp continuous_fst).prodMk continuous_snd))
      (fun z ↦ h.strictConvex (L z)) (x₀ := s) (y₀ := u.2)
      (fun q ↦ by rw [← hus]; exact hm q)
      (V := (fun z ↦ (L z.1, z.2)) ⁻¹' dom)
      ((h.isOpen.preimage ((hL.comp continuous_fst).prodMk continuous_snd)).mem_nhds
        (show (L s, u.2) ∈ dom by rw [← hus]; exact hu))
    filter_upwards [hev] with z ⟨q, hq, hqm⟩
    exact ⟨(L z, q), ⟨hq, hLs z, hqm⟩, rfl⟩
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨0, left_mem_Icc.2 zero_le_one⟩,
    c, ⟨h.centre_mem, left_mem_segment ℝ _ _, h.centre_min⟩, by simp [L]⟩
  obtain ⟨u, ⟨hu, -, hm⟩, hus⟩ :=
    huniv ▸ mem_univ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
  have hp : u.1 = p := by simpa [L] using hus
  subst hp
  exact ⟨u.2, hu, hm⟩

/-- The least points along `q` over a segment from the centre are connected. -/
theorem isPreconnected_min_segment {p : Fin k → ℝ} (hbox : ∀ i, p i ∈ Ioo (lo i) (hi i))
    {a' : ℝ} (ha' : a < a') (ha : ∀ q, a' ≤ F (p, q)) :
    IsPreconnected {u | u ∈ dom ∧ u.1 ∈ segment ℝ c.1 p ∧ ∀ q, F u ≤ F (u.1, q)} := by
  refine isPreconnected_of_image (f := Prod.fst) (h.isCompact_min_segment hle hbox ha' ha)
    continuous_fst.continuousOn (fun u hu v hv e ↦ Prod.ext e (h.eq_of_min hu.2.2 ?_)) ?_
  · exact fun q ↦ e ▸ hv.2.2 q
  convert (convex_segment c.1 p).isPreconnected using 1
  refine subset_antisymm (image_subset_iff.2 fun u hu ↦ hu.2.1) fun x hx ↦ ?_
  obtain ⟨q, hq, hm⟩ := h.exists_min_mem hle (h.mem_box_segment hbox hx)
    (lt_min ha' (h.mem_box c h.centre_mem).2.2.1) fun q ↦ h.le_on_segment ha hx q
  exact ⟨(x, q), ⟨hq, hx, hm⟩, rfl⟩

/-- **The least points along `q` above a level are connected.** -/
theorem isPreconnected_fold {a' : ℝ} (ha' : a < a') (hc : a' ≤ F c) :
    IsPreconnected {u | u ∈ dom ∧ (∀ q, F u ≤ F (u.1, q)) ∧ a' ≤ F u} := by
  refine isPreconnected_of_forall c fun u hu ↦ ?_
  obtain ⟨hud, hum, hua⟩ := hu
  refine ⟨{v | v ∈ dom ∧ v.1 ∈ segment ℝ c.1 u.1 ∧ ∀ q, F v ≤ F (v.1, q)},
    fun v hv ↦ ⟨hv.1, hv.2.2, ?_⟩,
    ⟨h.centre_mem, left_mem_segment ℝ _ _, h.centre_min⟩, ⟨hud, right_mem_segment ℝ _ _, hum⟩,
    h.isPreconnected_min_segment hle (h.mem_box u hud).1 ha' fun q ↦ hua.trans (hum q)⟩
  exact (le_min le_rfl hc).trans
    (Prod.eta v ▸ h.le_on_segment (fun q ↦ hua.trans (hum q)) hv.2.1 v.2)

/-- **Over rows above the level the member below a height is connected**: along a segment towards
the minimum the value stays in the window and the untimed times off their cuts. -/
theorem isPreconnected_below {R : Set (Fin k → ℝ)} (hR : Convex ℝ R) (hcR : c.1 ∈ R)
    (hRbox : ∀ p ∈ R, ∀ i, p i ∈ Ioo (lo i) (hi i))
    (hRa : ∀ p ∈ R, ∃ a' > a, ∀ q, a' ≤ F (p, q)) {b' : ℝ} (hb' : b' < b) (hcb : F c ≤ b') :
    IsPreconnected {u | u ∈ dom ∧ u.1 ∈ R ∧ F u ≤ b'} := by
  set T := {u | u ∈ dom ∧ u.1 ∈ R ∧ F u ≤ b'}
  refine isPreconnected_of_forall c fun u hu ↦ ?_
  obtain ⟨hud, huR, huF⟩ := hu
  obtain ⟨a', ha', ha⟩ := hRa _ huR
  obtain ⟨q, hq, hm⟩ := h.exists_min_mem hle (hRbox _ huR) ha' ha
  have hqb : F (u.1, q) ≤ b' := ((hm c.2).trans (hle u.1)).trans hcb
  set L : ℝ → (Fin k → ℝ) × Y := fun s ↦ (u.1, AffineMap.lineMap u.2 q s)
  have hL : Continuous L := continuous_const.prodMk AffineMap.lineMap_continuous
  have hLb : ∀ s ∈ Icc (0 : ℝ) 1, F (L s) ≤ b' := fun s hs ↦
    ((h.strictConvex u.1).convexOn.le_max_of_mem_segment trivial trivial
      (segment_eq_image_lineMap ℝ u.2 q ▸ mem_image_of_mem _ hs)).trans (max_le huF hqb)
  have hsub : L '' Icc 0 1 ⊆ T := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    set L' : Icc (0 : ℝ) 1 → (Fin k → ℝ) × Y := fun s ↦ L s
    have hL' : Continuous L' := hL.comp continuous_subtype_val
    have hC := h.isCompact_below (isCompact_singleton (x := u.1))
      (fun x hx ↦ hx ▸ hRbox _ huR) ha' hb' fun x hx q ↦ hx ▸ ha q
    have e : L' ⁻¹' dom = L' ⁻¹' {v | v ∈ dom ∧ v.1 ∈ ({u.1} : Set _) ∧ F v ≤ b'} :=
      Set.ext fun s ↦ ⟨fun hs ↦ ⟨hs, rfl, hLb s s.2⟩, fun hs ↦ hs.1⟩
    have huniv := IsClopen.eq_univ ⟨e ▸ hC.isClosed.preimage hL', h.isOpen.preimage hL'⟩
      ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, show L 0 ∈ dom by simpa [L] using hud⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(huniv ▸ mem_univ (⟨s, hs⟩ : Icc (0 : ℝ) 1) :), huR, hLb s hs⟩
  set M := {v | v ∈ dom ∧ v.1 ∈ segment ℝ c.1 u.1 ∧ ∀ q, F v ≤ F (v.1, q)}
  have hM : M ⊆ T := fun v hv ↦
    ⟨hv.1, hR.segment_subset hcR huR hv.2.1, ((hv.2.2 c.2).trans (hle v.1)).trans hcb⟩
  exact ⟨M ∪ L '' Icc 0 1, union_subset hM hsub,
    Or.inl ⟨h.centre_mem, left_mem_segment ℝ _ _, h.centre_min⟩,
    Or.inr ⟨0, left_mem_Icc.2 zero_le_one, by simp [L]⟩,
    (h.isPreconnected_min_segment hle (hRbox _ huR) ha' ha).union (u.1, q)
      ⟨hq, right_mem_segment ℝ _ _, hm⟩ ⟨1, right_mem_Icc.2 zero_le_one, by simp [L]⟩
      (isPreconnected_Icc.image _ hL.continuousOn)⟩

end Proper

end BoxMember

end CobordismGeneral
