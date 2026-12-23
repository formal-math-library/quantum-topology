/-
Double bands of compact locally bicollared subsets.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleBand.Push
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma

/-!
# Double bands

A closed locally bicollared subset `S` of a compact space has a double band: a double covering
`E → S` and a map of `E × [0, 1)` that starts at the covering, is elsewhere an open embedding
into the complement of `S`, and covers neighbourhoods of `S`.  The image of a level is a two-sided
double of `S`.  A band given over an open piece can be kept over a closed part of it.

## Main definitions

* `Canon.IsBand`: a band over an open piece of a subset;
* `Canon.DoubleBand`: a double band.

## Main results

* `Canon.exists_doubleBand`: double bands exist;
* `Canon.exists_doubleBand_extending`: double bands that extend a given band;
* `Canon.IsBand.mem_manifoldBoundary_iff`: bands preserve the boundary.
-/

open Set Filter Topology

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] {S : Set M}

/-- A band over an open piece of a subset, which it meets in its middle only. -/
structure IsBand (b : OpenPartialHomeomorph (S × ℝ) M) (U : Set S) : Prop where
  isOpen : IsOpen U
  source_eq : b.source = U ×ˢ Ioo (-1 : ℝ) 1
  apply_zero : ∀ u ∈ U, b (u, 0) = u
  apply_mem_iff : ∀ q ∈ b.source, b q ∈ S ↔ q.2 = 0

/-- A double band of a subset: the two sides of the subset, with a collar of them into the
complement. -/
structure DoubleBand (S : Set M) (E : Type u) [TopologicalSpace E] where
  /-- The collar. -/
  map : E × ℝ → M
  /-- The covering by the sides. -/
  proj : C(E, S)
  /-- The exchange of the two sides. -/
  flip : E ≃ₜ E
  continuousOn_map : ContinuousOn map (univ ×ˢ Ico (0 : ℝ) 1)
  map_zero : ∀ e, map (e, 0) = proj e
  mem_iff : ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, map (e, t) ∈ S ↔ t = 0
  isOpenEmbedding_map : IsOpenEmbedding ((univ ×ˢ Ioo (0 : ℝ) 1).domRestrict map)
  isOpen_image : ∀ b ∈ Ioc (0 : ℝ) 1, IsOpen (map '' (univ ×ˢ Ico (0 : ℝ) b))
  surjective_proj : Function.Surjective proj
  isLocalHomeomorph_proj : IsLocalHomeomorph proj
  flip_ne : ∀ e, flip e ≠ e
  flip_flip : ∀ e, flip (flip e) = e
  proj_flip : ∀ e, proj (flip e) = proj e
  eq_or_flip : ∀ {e e'}, proj e' = proj e → e' = e ∨ e' = flip e

namespace BandAtlas

variable {ι : Type} [Fintype ι] [T2Space M] (B : BandAtlas S ι)

theorem isLocalHomeomorph_fst :
    IsLocalHomeomorph (fun e : B.sides => (⟨e.1.1, e.2.2⟩ : S)) := by
  intro e
  obtain ⟨i, hi⟩ := B.exists_weight_pos e.2.2
  obtain ⟨ε, hε, he⟩ := exists_halfBand_zero e.2 (B.mem_target hi)
  set V : Set S := {u | 0 < B.weight i u}
  have hdom : ∀ u ∈ V, u ∈ B.dom i := fun u hu => (B.symm_coe (B.mem_target hu)).1
  have hmem : ∀ u : S, u ∈ V → B.halfBand i ε (u, 0) ∈ B.sides := fun u hu =>
    ⟨halfBand_mem_cut hε ⟨hdom u hu, left_mem_Ico.2 one_pos⟩, by
      show B.side i ε (u, 0) ∈ S
      rw [side_zero (hdom u hu)]; exact u.2⟩
  have hval : ∀ u : S, u ∈ V → ε * (B.halfBand i ε (u, 0)).2 i = B.weight i u := fun u hu => by
    rw [halfBand_apply_self hε ⟨hdom u hu, left_mem_Ico.2 one_pos⟩, side_zero (hdom u hu),
      ← mul_assoc, ← sq, ← sq_abs, hε]
    ring
  have hinv : ∀ a : B.sides, 0 < ε * a.1.2 i →
      (⟨a.1.1, a.2.2⟩ : S) ∈ V ∧ B.halfBand i ε (⟨a.1.1, a.2.2⟩, 0) = a.1 := by
    intro a ha
    have hT := B.mem_target_of_ne_zero a.2.1 (right_ne_zero_of_mul ha.ne')
    obtain ⟨ε', hε', he'⟩ := exists_halfBand_zero a.2 hT
    have hw := halfBand_apply_self hε' (q := ((⟨a.1.1, a.2.2⟩ : S), (0 : ℝ)))
      ⟨(B.symm_coe (u := ⟨a.1.1, a.2.2⟩) hT).1, left_mem_Ico.2 one_pos⟩
    rw [he', side_zero (B.symm_coe (u := ⟨a.1.1, a.2.2⟩) hT).1] at hw
    have := B.weight_nonneg i a.1.1
    rw [hw] at ha
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hε' with rfl | rfl <;>
      first | exact ⟨show 0 < B.weight i a.1.1 by linarith, he'⟩ | linarith
  classical
  let sec : S → B.sides := fun u => if hu : u ∈ V then ⟨_, hmem u hu⟩ else e
  refine ⟨{
    toFun := fun a => ⟨a.1.1, a.2.2⟩
    invFun := sec
    source := {a | 0 < ε * a.1.2 i}
    target := V
    map_source' := fun a ha => (hinv a ha).1
    map_target' := fun u hu => by
      show 0 < ε * (sec u).1.2 i
      simp only [sec, dif_pos hu]
      exact hu.trans_eq (hval u hu).symm
    left_inv' := fun a ha => by
      simp only [sec, dif_pos (hinv a ha).1]
      exact Subtype.ext (hinv a ha).2
    right_inv' := fun u hu => by
      simp only [sec, dif_pos hu]
      exact Subtype.ext (side_zero (hdom u hu))
    open_source := isOpen_lt continuous_const (by fun_prop)
    open_target := isOpen_lt continuous_const (by fun_prop)
    continuousOn_toFun := by fun_prop
    continuousOn_invFun := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
        ((continuousOn_halfBand hε).comp (f := fun u : S => (u, (0 : ℝ))) (by fun_prop)
          fun u hu => ⟨hdom u hu, left_mem_Ico.2 one_pos⟩) fun u hu => ?_)
      simp only [Function.comp_apply, sec, dif_pos hu] }, ?_, rfl⟩
  show 0 < ε * e.1.2 i
  rw [← he, hval _ hi]
  exact hi

variable [CompactSpace M]

/-- An atlas of bands gives a double band, linear in a band over the points at which its part of
unity is one. -/
theorem exists_doubleBand (hS : IsClosed S) :
    ∀ i₀ : Option ι, ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E)
      (_ : T2Space E) (D : DoubleBand S E),
      (∀ T : Set M, (∀ i, ∀ q ∈ (B.band i).source, B.band i q ∈ T ↔ (q.1 : M) ∈ T) →
        ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) ∈ T ↔ (D.proj e : M) ∈ T) ∧
      ∀ i ∈ i₀, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ e, B.part i (D.proj e) = 1 → ∃ ε : ℝ, |ε| = 1 ∧
        ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = B.band i (D.proj e, ε * (c * t)) := by
  classical
  intro i₀
  obtain ⟨down, up, hP, hformula⟩ : ∃ down up, B.IsPush Finset.univ down up ∧
      ∀ i ∈ i₀, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ e ∈ B.sides, B.part i e.1 = 1 → ∃ ε : ℝ, |ε| = 1 ∧
        ∀ s ∈ Icc (-(1 / 2) : ℝ) 0,
          (up (e, s)).1.1 = B.band i (((B.band i).symm e.1).1, ε * (c * (2 * s + 1))) := by
    cases i₀ with
    | none =>
      obtain ⟨d, u, h, -⟩ := isPush_empty.exists_isPush_univ (B := B) hS
      exact ⟨d, u, h, fun i hi => absurd hi (Option.not_mem_none i)⟩
    | some i =>
      obtain ⟨d₀, u₀, h₀, c, hc, hc1, hf⟩ := B.exists_isPush_step hS i
      obtain ⟨d, u, h, hfix⟩ := h₀.exists_isPush_univ hS
      refine ⟨d, u, h, fun j hj => ?_⟩
      obtain rfl : i = j := Option.mem_some_iff.1 hj
      refine ⟨c, hc, hc1, fun e he hpart => ?_⟩
      obtain ⟨ε, hε, -, hup⟩ := hf e he hpart
      refine ⟨ε, hε, fun s hs => ?_⟩
      rw [hfix e he (fun l hl => ?_) s ⟨by linarith [hs.1], hs.2⟩, hup s hs]
      have hsum := B.sum_part e.1 he.2
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hpart, add_eq_right,
        Finset.sum_eq_zero_iff_of_nonneg fun l _ => B.part_nonneg l e.1] at hsum
      exact hsum l (Finset.mem_erase.2 ⟨fun h => hl (by simp [h]), Finset.mem_univ l⟩)
  have hlevel : ∀ x ∈ S, B.level Finset.univ x = 1 := fun x hx => by
    rw [level_apply]; exact B.sum_part x hx
  let h : B.sides × ℝ → M := fun p => (up (p.1.1, (p.2 - 1) / 2)).1.1
  have hwide : ∀ (e : B.sides) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → ((e : M × (ι → ℝ)), (t - 1) / 2) ∈
      B.wide := fun e t ht => B.mk_mem_wide e.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hzero : ∀ e : B.sides, up (e.1, (0 - 1) / 2) = (e.1, 0) := fun e => by
    have h1 := hP.down_zero e.1 e.2
    rw [hlevel _ e.2.2] at h1
    rw [show ((0 : ℝ) - 1) / 2 = -1 / 2 by norm_num, ← h1]
    exact hP.up_down (B.mk_mem_wide e.2 ⟨by norm_num, le_rfl⟩)
  have hh0 : ∀ e : B.sides, h (e, 0) = e.1.1 := fun e => by
    show (up (e.1, (0 - 1) / 2)).1.1 = _
    rw [hzero e]
  have hoff : ∀ (e : B.sides) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 → h (e, t) ∉ S := fun e t ht hmem => by
    have hw := hwide e t ⟨by linarith [ht.1], ht.2⟩
    have := hP.down_low _ (hP.mapsTo_up hw) hmem
    rw [hP.down_up hw, hlevel _ e.2.2] at this
    linarith [ht.1, this.2]
  -- the inverse of the collar
  let γ : M → (M × (ι → ℝ)) × ℝ := fun x => down ((x, B.record x), 0)
  have hγwide : ∀ x, x ∉ S → ((x, B.record x), (0 : ℝ)) ∈ B.wide := fun x hx =>
    ⟨B.mk_record_mem_cut hx, ⟨by norm_num, le_rfl⟩, Or.inl rfl⟩
  have hγh : ∀ (e : B.sides) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 → γ (h (e, t)) = (e.1, (t - 1) / 2) := by
    intro e t ht
    have hw := hwide e t ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨hc, -, hor⟩ := hP.mapsTo_up hw
    have h0 : (up (e.1, (t - 1) / 2)).2 = 0 := hor.resolve_right (hoff e t ht)
    have heq : ((h (e, t), B.record (h (e, t))), (0 : ℝ)) = up (e.1, (t - 1) / 2) :=
      Prod.ext (B.eq_mk_record hc (hoff e t ht)).symm h0.symm
    show down _ = _
    rw [heq]
    exact hP.down_up hw
  have hhγ : ∀ x, x ∉ S → (γ x).2 < 0 → ∃ (e : B.sides) (t : ℝ),
      t ∈ Ioo (0 : ℝ) 1 ∧ h (e, t) = x ∧ (t - 1) / 2 = (γ x).2 := by
    intro x hx hlt
    obtain ⟨hc, hI, hor⟩ := hP.mapsTo_down (hγwide x hx)
    have he : (γ x).1 ∈ B.sides := ⟨hc, hor.resolve_left hlt.ne⟩
    have hup : up (γ x) = ((x, B.record x), 0) := hP.up_down (hγwide x hx)
    refine ⟨⟨_, he⟩, 2 * (γ x).2 + 1, ⟨?_, by linarith⟩, ?_, by ring⟩
    · by_contra hle
      have := hP.up_low _ (hP.mapsTo_down (hγwide x hx)) he.2
        (show (γ x).2 ≤ _ by rw [hlevel _ he.2]; linarith [not_lt.1 hle])
      rw [show down ((x, B.record x), 0) = γ x from rfl, hup] at this
      exact hx this
    · show (up ((γ x).1, (2 * (γ x).2 + 1 - 1) / 2)).1.1 = x
      rw [show (2 * (γ x).2 + 1 - 1) / 2 = (γ x).2 by ring, hup]
  have hγc : ContinuousOn γ Sᶜ :=
    hP.continuousOn_down.comp ((continuousOn_id.prodMk fun x hx =>
      (B.continuousAt_record hx).continuousWithinAt).prodMk continuousOn_const)
      fun x hx => hγwide x hx
  have hhc : ContinuousOn h (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (continuous_fst.comp_continuousOn
      (hP.continuousOn_up.comp (by fun_prop) fun p hp => hwide p.1 p.2 hp.2))
  let D : DoubleBand S B.sides :=
    { map := h
      proj := ⟨fun e => ⟨e.1.1, e.2.2⟩, by fun_prop⟩
      flip :=
        { toFun := fun e => ⟨(e.1.1, -e.1.2), neg_mem_sides e.2⟩
          invFun := fun e => ⟨(e.1.1, -e.1.2), neg_mem_sides e.2⟩
          left_inv := fun e => Subtype.ext (by simp)
          right_inv := fun e => Subtype.ext (by simp)
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      continuousOn_map := hhc.mono (prod_mono Subset.rfl
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
      map_zero := hh0
      mem_iff := fun e t ht => by
        refine ⟨fun hm => ?_, fun h0 => by rw [h0, hh0]; exact e.2.2⟩
        by_contra hne
        exact hoff e t ⟨ht.1.lt_of_ne (Ne.symm hne), ht.2.le⟩ hm
      isOpenEmbedding_map := ?_
      isOpen_image := ?_
      surjective_proj := fun u => by
        obtain ⟨i, hi⟩ := B.exists_weight_pos u.2
        have hu := (B.symm_coe (B.mem_target hi)).1
        refine ⟨⟨B.halfBand i 1 (u, 0), halfBand_mem_cut (by simp) ⟨hu, left_mem_Ico.2 one_pos⟩,
          ?_⟩, Subtype.ext (side_zero hu)⟩
        show B.side i 1 (u, 0) ∈ S
        rw [side_zero hu]
        exact u.2
      isLocalHomeomorph_proj := B.isLocalHomeomorph_fst
      flip_ne := fun e he => snd_ne_zero e.2 <| by
        have : -e.1.2 = e.1.2 := congrArg (fun a : B.sides => a.1.2) he
        exact funext fun j => show e.1.2 j = 0 by
          linarith [show -e.1.2 j = e.1.2 j from congrFun this j]
      flip_flip := fun e => Subtype.ext (by simp)
      proj_flip := fun e => rfl
      eq_or_flip := fun {e e'} he => (eq_or_eq_neg e.2 e'.2 (congrArg Subtype.val he)).imp
        Subtype.ext Subtype.ext }
  · have := isCompact_iff_compactSpace.1 (B.isCompact_sides hS)
    refine ⟨B.sides, inferInstance, inferInstance, inferInstance, D, fun T hT e t ht => ?_,
      fun i hi => ?_⟩
    · exact hP.up_mem_iff T hT _ (hwide e t ⟨by linarith [ht.1], ht.2.le⟩)
    · obtain ⟨c, hc, hc1, hf⟩ := hformula i hi
      refine ⟨c, hc, hc1, fun e he => ?_⟩
      obtain ⟨ε, hε, hup⟩ := hf e.1 e.2 he
      refine ⟨ε, hε, fun t ht => ?_⟩
      have hT : (e : M × (ι → ℝ)).1 ∈ (B.band i).target :=
        B.mem_target (B.tsupport_part i (subset_tsupport _ (by
          rw [Function.mem_support, show B.part i e.1.1 = 1 from he]; exact one_ne_zero)))
      show h (e, t) = _
      simp only [h]
      rw [hup _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, (B.symm_coe (u := ⟨e.1.1, e.2.2⟩) hT).2,
        show 2 * ((t - 1) / 2) + 1 = t by ring]
      rfl
  · set R : Set M := Sᶜ ∩ γ ⁻¹' {p | p.2 < 0}
    have hR : IsOpen R :=
      hγc.isOpen_inter_preimage hS.isOpen_compl (isOpen_lt continuous_snd continuous_const)
    have hfR : ∀ p : ↥((univ : Set B.sides) ×ˢ Ioo (0 : ℝ) 1),
        (univ ×ˢ Ioo (0 : ℝ) 1).domRestrict h p ∈ R := fun p =>
      ⟨hoff p.1.1 p.1.2 ⟨p.2.2.1, p.2.2.2.le⟩, by
        show (γ (h (p.1.1, p.1.2))).2 < 0
        rw [hγh p.1.1 p.1.2 ⟨p.2.2.1, p.2.2.2.le⟩]
        show (p.1.2 - 1) / 2 < 0
        linarith [p.2.2.2]⟩
    have hf : Continuous ((univ ×ˢ Ioo (0 : ℝ) 1).domRestrict h) :=
      (hhc.mono (prod_mono Subset.rfl (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_left (by norm_num))))).domRestrict
    let f' : ↥((univ : Set B.sides) ×ˢ Ioo (0 : ℝ) 1) → R := fun p => ⟨_, hfR p⟩
    have hf' : IsEmbedding f' := by
      refine IsEmbedding.of_comp (hf.subtype_mk hfR)
        ((hγc.mono inter_subset_left).domRestrict) ?_
      have : R.domRestrict γ ∘ f' =
          (Prod.map Subtype.val fun t => (t - 1) / 2) ∘ Subtype.val := funext fun p =>
        hγh p.1.1 p.1.2 ⟨p.2.2.1, p.2.2.2.le⟩
      rw [this]
      refine (IsEmbedding.subtypeVal.prodMap ?_).comp IsEmbedding.subtypeVal
      rw [show (fun t : ℝ => (t - 1) / 2) = (Homeomorph.addRight (-1 : ℝ)).trans
        (Homeomorph.mulRight₀ (1 / 2) (by norm_num)) from
          funext fun t => by simp [sub_eq_add_neg, div_eq_mul_inv]]
      exact Homeomorph.isEmbedding _
    refine ⟨IsEmbedding.subtypeVal.comp hf', ?_⟩
    suffices range ((univ ×ˢ Ioo (0 : ℝ) 1).domRestrict h) = R by rw [this]; exact hR
    refine Subset.antisymm (range_subset_iff.2 hfR) fun x hx => ?_
    obtain ⟨e, t, ht, rfl, -⟩ := hhγ x hx.1 hx.2
    exact ⟨⟨(e, t), mem_univ _, ht⟩, rfl⟩
  · intro b hb
    have hcomp : IsCompact (B.cut ∩
        (fun p => down (p, (0 : ℝ))) ⁻¹' {p | (b - 1) / 2 ≤ p.2}) :=
      B.isCompact_cut.of_isClosed_subset
        ((hP.continuousOn_down.comp (f := fun p => (p, (0 : ℝ))) (by fun_prop)
          fun p hp => (⟨hp, ⟨by norm_num, le_rfl⟩, Or.inl rfl⟩ : (p, (0 : ℝ)) ∈ B.wide))
          |>.preimage_isClosed_of_isClosed B.isClosed_cut
            (isClosed_le continuous_const continuous_snd)) inter_subset_left
    convert (hcomp.image continuous_fst).isClosed.isOpen_compl using 1
    ext x
    constructor
    · rintro ⟨⟨e, t⟩, ⟨-, ht⟩, rfl⟩ ⟨c, ⟨hc, hcle⟩, hcx⟩
      change (b - 1) / 2 ≤ (down (c, 0)).2 at hcle
      rcases ht.1.lt_or_eq with ht0 | ht0
      · have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht.2.le.trans hb.2⟩
        rw [B.eq_mk_record hc (hcx ▸ hoff e t ht1), hcx] at hcle
        rw [show down ((h (e, t), B.record (h (e, t))), 0) = γ (h (e, t)) from rfl,
          hγh e t ht1] at hcle
        dsimp only at hcle
        linarith [ht.2]
      · have hcS : c.1 ∈ S := by
          subst ht0
          rw [hcx, hh0]
          exact e.2.2
        rw [hP.down_zero c ⟨hc, hcS⟩, hlevel _ hcS] at hcle
        dsimp only at hcle
        linarith [hb.1]
    · intro hx
      by_cases hxS : x ∈ S
      · obtain ⟨e, he⟩ : ∃ e : B.sides, (e : M × (ι → ℝ)).1 = x := by
          obtain ⟨i, hi⟩ := B.exists_weight_pos hxS
          have hu := (B.symm_coe (u := ⟨x, hxS⟩) (B.mem_target hi)).1
          refine ⟨⟨B.halfBand i 1 (⟨x, hxS⟩, 0),
            halfBand_mem_cut (by simp) ⟨hu, left_mem_Ico.2 one_pos⟩, ?_⟩, side_zero hu⟩
          show B.side i 1 (⟨x, hxS⟩, 0) ∈ S
          rw [side_zero hu]
          exact hxS
        exact ⟨(e, 0), ⟨mem_univ _, le_rfl, hb.1⟩, (hh0 e).trans he⟩
      · have hlt : (γ x).2 < (b - 1) / 2 := lt_of_not_ge fun hle =>
          hx ⟨(x, B.record x), ⟨B.mk_record_mem_cut hxS, hle⟩, rfl⟩
        obtain ⟨e, t, ht, he, hts⟩ := hhγ x hxS (hlt.trans_le (by linarith [hb.2]))
        exact ⟨(e, t), ⟨mem_univ _, ht.1.le, by linarith⟩, he⟩

end BandAtlas

/-- A locally bicollared subset has bands about its points. -/
theorem IsLocallyBicollared.exists_isBand (hb : IsLocallyBicollared S) (x : S) :
    ∃ b U, IsBand b U ∧ x ∈ U := by
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := hb x
  have : Nonempty (U × Ioo (-1 : ℝ) 1) := ⟨(⟨x, hxU⟩, ⟨0, by simp⟩)⟩
  set e := (hU.isOpenEmbedding_subtypeVal.prodMap
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _
  set φ := e.symm.trans (hc.toOpenPartialHomeomorph c)
  have hφ : ∀ (v : S) (t : ℝ) (hv : v ∈ U) (ht : t ∈ Ioo (-1 : ℝ) 1),
      (v, t) ∈ φ.source ∧ φ (v, t) = c (⟨v, hv⟩, ⟨t, ht⟩) := by
    intro v t hv ht
    have h1 : (v, t) = e (⟨v, hv⟩, ⟨t, ht⟩) := rfl
    rw [h1]
    refine ⟨⟨e.map_source (mem_univ _), mem_univ _⟩, ?_⟩
    simp only [φ, OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.left_inv (mem_univ _)]
    rfl
  have hφs : ∀ q ∈ φ.source, q.1 ∈ U ∧ q.2 ∈ Ioo (-1 : ℝ) 1 := by
    rintro q ⟨⟨a, -, rfl⟩, -⟩
    exact ⟨a.1.2, a.2.2⟩
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
  have hx0 : (x, (0 : ℝ)) ∈ φ.source ∩ φ ⁻¹' W := by
    obtain ⟨h1, h2⟩ := hφ x 0 hxU ⟨by norm_num, by norm_num⟩
    refine ⟨h1, ?_⟩
    show φ (x, 0) ∈ W
    rw [h2, hc₀]
    exact hWU.symm.subset hxU
  obtain ⟨T, J, hT, hJ, hxT, hJ0, hTJ⟩ :=
    isOpen_prod_iff.1 (φ.isOpen_inter_preimage hW) x 0 hx0
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ 0 hJ0
  set σ := ((Homeomorph.refl S).prodCongr (Homeomorph.mulLeft₀ r hr.ne')).toOpenPartialHomeomorph
  have hin : ∀ q ∈ T ×ˢ Ioo (-1 : ℝ) 1, σ q ∈ φ.source ∩ φ ⁻¹' W := fun q hq =>
    hTJ ⟨hq.1, hrJ (by
      show dist (r * q.2) 0 < r
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr (abs_lt.2 hq.2))⟩
  refine ⟨(σ.trans φ).restrOpen (T ×ˢ Ioo (-1 : ℝ) 1) (hT.prod isOpen_Ioo), T,
    ⟨hT, ?_, fun u hu => ?_, fun q hq => ?_⟩, hxT⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 fun q hq => ⟨mem_univ _, (hin q hq).1⟩
  · have hu0 := hin (u, 0) ⟨hu, by norm_num, by norm_num⟩
    have hσ : σ (u, 0) = (u, 0) := by simp [σ]
    rw [hσ] at hu0
    obtain ⟨hv, ht⟩ := hφs _ hu0.1
    show φ (σ (u, 0)) = u
    rw [hσ, (hφ u 0 hv ht).2]
    exact hc₀ _
  · have hq' := hin q hq.2
    show φ (σ q) ∈ S ↔ q.2 = 0
    have hσ : σ q = (q.1, r * q.2) := rfl
    rw [hσ] at hq' ⊢
    obtain ⟨hv, ht⟩ := hφs _ hq'.1
    constructor
    · intro hS
      have hyU : (⟨_, hS⟩ : S) ∈ U := hWU.subset hq'.2
      obtain ⟨h1, h2⟩ := hφ ⟨_, hS⟩ 0 hyU ⟨by norm_num, by norm_num⟩
      rw [hc₀] at h2
      have := congrArg Prod.snd (φ.injOn hq'.1 h1 h2.symm)
      exact (mul_eq_zero.1 this).resolve_left hr.ne'
    · intro h0
      simp only [h0, mul_zero] at hv ⊢
      rw [(hφ q.1 0 hv ⟨by norm_num, by norm_num⟩).2, hc₀]
      exact q.1.2

/-- Finitely many bands with open sets inside them that cover the subset form an atlas. -/
theorem exists_bandAtlas [T2Space M] [CompactSpace M] (hS : IsClosed S) {n : ℕ}
    (b : Fin n → OpenPartialHomeomorph (S × ℝ) M) (U : Fin n → Set S)
    (hb : ∀ i, IsBand (b i) (U i)) (s : Fin n → Set M) (hs : ∀ i, IsOpen (s i))
    (hsb : ∀ i, s i ⊆ (b i).target) (hcov : S ⊆ ⋃ i, s i) :
    ∃ B : BandAtlas S (Fin n), B.band = b ∧ ∀ i, tsupport (B.part i) ⊆ s i := by
  obtain ⟨f, hfs, hsum, hmem, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hs hS.isCompact hcov
  have hw : ∀ i, ∃ w : C(M, ℝ), tsupport w ⊆ s i ∧ EqOn w 1 (tsupport (f i)) ∧
      ∀ x, w x ∈ Icc (0 : ℝ) 1 := by
    intro i
    obtain ⟨K, hK, hfK, hKs⟩ :=
      exists_compact_between (isClosed_tsupport (f i)).isCompact (hs i) (hfs i)
    obtain ⟨w, hw1, hw0, -, hw⟩ := exists_continuous_one_zero_of_isCompact
      (isClosed_tsupport (f i)).isCompact isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hfK)
    refine ⟨w, (closure_minimal (fun x hx => ?_) hK.isClosed).trans hKs, hw1, hw⟩
    by_contra hxK
    exact hx (hw0 fun h => hxK (interior_subset h))
  choose w hws hw1 hw using hw
  exact ⟨{
    band := b
    dom := U
    isOpen_dom := fun i => (hb i).isOpen
    source_eq := fun i => (hb i).source_eq
    band_zero := fun i => (hb i).apply_zero
    band_mem_iff := fun i => (hb i).apply_mem_iff
    weight := w
    weight_nonneg := fun i x => (hw i x).1
    weight_le_one := fun i x => (hw i x).2
    tsupport_weight := fun i => (hws i).trans (hsb i)
    part := f
    part_nonneg := fun i x => (hmem i x).1
    tsupport_part := fun i x hx => by simp [hw1 i hx]
    sum_part := fun x hx => by simpa using hsum hx }, rfl, hfs⟩

theorem IsBand.mem_target {b : OpenPartialHomeomorph (S × ℝ) M} {U : Set S} (h : IsBand b U)
    {u : S} (hu : u ∈ U) : (u : M) ∈ b.target := by
  rw [← h.apply_zero u hu]
  exact b.map_source (h.source_eq ▸ ⟨hu, by norm_num, by norm_num⟩)

/-- A closed locally bicollared subset of a compact space has a double band, which preserves
every set that all bands preserve. -/
theorem exists_doubleBand [T2Space M] [CompactSpace M] (hS : IsClosed S)
    (hb : IsLocallyBicollared S) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (D : DoubleBand S E),
      ∀ T : Set M, (∀ (b : OpenPartialHomeomorph (S × ℝ) M) (U : Set S), IsBand b U →
          ∀ q ∈ b.source, b q ∈ T ↔ (q.1 : M) ∈ T) →
        ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) ∈ T ↔ (D.proj e : M) ∈ T := by
  choose b U hbU hxU using hb.exists_isBand
  obtain ⟨F, hF⟩ := hS.isCompact.elim_finite_subcover (fun x : S => (b x).target)
    (fun x => (b x).open_target) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hbU _).mem_target (hxU _)⟩
  let g : Fin F.card → S := fun k => F.equivFin.symm k
  obtain ⟨B, hBb, -⟩ := exists_bandAtlas hS (fun k => b (g k)) (fun k => U (g k))
    (fun k => hbU _) (fun k => (b (g k)).target) (fun k => (b (g k)).open_target)
    (fun k => Subset.rfl) (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF hx)
      exact mem_iUnion.2 ⟨F.equivFin ⟨y, hy⟩, by simpa [g] using hxy⟩)
  obtain ⟨E, i1, i2, i3, D, hD, -⟩ := B.exists_doubleBand hS none
  exact ⟨E, i1, i2, i3, D, fun T hT => hD T fun k => by rw [hBb]; exact hT _ _ (hbU _)⟩

/-- A double band may be taken linear in a given band over a closed part of its piece. -/
theorem exists_doubleBand_extending [T2Space M] [CompactSpace M] (hS : IsClosed S)
    (hb : IsLocallyBicollared S) {b₀ : OpenPartialHomeomorph (S × ℝ) M} {U₀ A : Set S}
    (hb₀ : IsBand b₀ U₀) (hA : IsClosed A) (hAU : A ⊆ U₀) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (D : DoubleBand S E),
      (∀ T : Set M, (∀ (b : OpenPartialHomeomorph (S × ℝ) M) (U : Set S), IsBand b U →
          ∀ q ∈ b.source, b q ∈ T ↔ (q.1 : M) ∈ T) →
        ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) ∈ T ↔ (D.proj e : M) ∈ T) ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ e, D.proj e ∈ A → ∃ ε : ℝ, |ε| = 1 ∧
        ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = b₀ (D.proj e, ε * (c * t)) := by
  choose b U hbU hxU using hb.exists_isBand
  set A' : Set M := Subtype.val '' A
  have hA' : IsClosed A' := hS.isClosedEmbedding_subtypeVal.isClosedMap A hA
  obtain ⟨F, hF⟩ := (hS.isCompact.diff b₀.open_target).elim_finite_subcover
    (fun x : S => (b x).target \ A') (fun x => (b x).open_target.sdiff hA') fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx.1⟩, (hbU _).mem_target (hxU _), by
        rintro ⟨a, ha, rfl⟩
        exact hx.2 (hb₀.mem_target (hAU ha))⟩
  let g : Fin F.card → S := fun k => F.equivFin.symm k
  obtain ⟨B, hBb, hBs⟩ := exists_bandAtlas hS (Fin.cons b₀ fun k => b (g k))
    (Fin.cons U₀ fun k => U (g k)) (Fin.cases hb₀ fun k => hbU _)
    (Fin.cons b₀.target fun k => (b (g k)).target \ A')
    (Fin.cases b₀.open_target fun k => (b (g k)).open_target.sdiff hA')
    (Fin.cases Subset.rfl fun k => sdiff_subset) fun x hx => by
      by_cases h0 : x ∈ b₀.target
      · exact mem_iUnion.2 ⟨0, h0⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF ⟨hx, h0⟩)
        exact mem_iUnion.2 ⟨(F.equivFin ⟨y, hy⟩).succ, by simpa [g] using hxy⟩
  obtain ⟨E, i1, i2, i3, D, hD, hlin⟩ := B.exists_doubleBand hS (some 0)
  obtain ⟨c, hc, hc1, hf⟩ := hlin 0 rfl
  refine ⟨E, i1, i2, i3, D, fun T hT => hD T fun k => ?_, c, hc, hc1, fun e he => ?_⟩
  · rw [hBb]
    exact Fin.cases (hT _ _ hb₀) (fun k => hT _ _ (hbU _)) k
  · have hzero : ∀ k : Fin F.card, B.part k.succ (D.proj e) = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport fun h => (hBs k.succ h).2 ⟨_, he, rfl⟩
    have hsum := B.sum_part _ (D.proj e).2
    rw [Fin.sum_univ_succ] at hsum
    simp only [hzero, Finset.sum_const_zero, add_zero] at hsum
    obtain ⟨ε, hε, hm⟩ := hf e hsum
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [hm t ht, hBb]
    rfl

/-- Bands of a surface preserve the boundary of the three-manifold. -/
theorem IsBand.mem_manifoldBoundary_iff {b : OpenPartialHomeomorph (S × ℝ) M} {U : Set S}
    (h : IsBand b U) (hS : IsTopologicalManifoldWithBoundary 2 S) {q : S × ℝ}
    (hq : q ∈ b.source) :
    b q ∈ manifoldBoundary 3 M ↔ (q.1 : M) ∈ manifoldBoundary 3 M := by
  have hq0 : (q.1, (0 : ℝ)) ∈ b.source := by
    rw [h.source_eq] at hq ⊢
    exact ⟨hq.1, by norm_num, by norm_num⟩
  have h1 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3) b hq
  have h2 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3) b hq0
  rw [h.apply_zero q.1 (h.source_eq ▸ hq0 : (q.1, (0 : ℝ)) ∈ U ×ˢ _).1] at h2
  rw [← h1, ← h2, hS.mem_manifoldBoundary_prod_real_iff, hS.mem_manifoldBoundary_prod_real_iff]

end Canon
