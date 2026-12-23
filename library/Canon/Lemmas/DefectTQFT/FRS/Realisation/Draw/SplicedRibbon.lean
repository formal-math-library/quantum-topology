/-
The ribbons of an outer part spliced with a drawn network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Inside
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Copy

/-!
# Ribbons spliced at fringes

A ribbon of an outer part continued into a drawn network either is the leg of a boundary field,
then it comes up its line through the band and ends outside, or it is continued in rings only.

## Main definitions

* `DefectTQFT.FRS.IsFringeSplice`: a drawn network and an outer part, spliced along the fringe.

## Main results

* `DefectTQFT.FRS.IsFringeSplice.clamp_cases`: continuations in rings.
* `DefectTQFT.FRS.IsFringeSplice.leg_ribbon`: continuations of legs of boundary fields.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

section

variable {O : Set X.carrier} {N N' : Network X} {r : Fin N'.graph.ribbons}
  {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {a b : ℝ} {σ : ℝ → ℝ}
  (hs : Network.IsSplicedStrand N N' O r f ν a b σ)
include hs

theorem Network.IsSplicedStrand.notMem_of_mem_Icc {τ : ℝ} (hτ : τ ∈ Icc a b) : (f τ).1 ∉ O :=
  (hs.outside τ (hs.mem_Icc hτ)).2 hτ

theorem Network.IsSplicedStrand.mem_of_mem_Ico {τ : ℝ} (hτ : τ ∈ Ico 0 a) : (f τ).1 ∈ O :=
  not_not.1 fun h => not_le.2 hτ.2
    ((hs.outside τ ⟨hτ.1, (hτ.2.trans_le (hs.lt.le.trans hs.le_one)).le⟩).1 h).1

theorem Network.IsSplicedStrand.mem_of_mem_Ioc {τ : ℝ} (hτ : τ ∈ Ioc b 1) : (f τ).1 ∈ O :=
  not_not.1 fun h => not_le.2 hτ.1
    ((hs.outside τ ⟨hs.nonneg.trans (hs.lt.le.trans hτ.1.le), hτ.2⟩).1 h).2

theorem Network.IsSplicedStrand.continuousOn_fst :
    ContinuousOn (fun τ => (f τ).1) (Icc (0 : ℝ) 1) :=
  continuous_fst.comp_continuousOn hs.framed.smooth.continuousOn

end

section

variable {H N : Network X} {c : Fin H.graph.coupons} {c₀ : Fin N.graph.coupons}

/-- The leg of a copy in a place is that of a leg of the original in that place. -/
theorem Network.IsCopy.exists_getElem? (h : Network.IsCopy H c N c₀) {top e : Bool} {i : ℕ}
    {r : Fin H.graph.ribbons} (hget : (H.graph.legs c top)[i]? = some (r, e)) :
    ∃ ρ, (N.graph.legs c₀ top)[i]? = some (ρ, e) ∧
      H.colouring.ribbon r = N.colouring.ribbon ρ ∧
      SameAt (H.strand r) (H.framing r) (RibbonGraphB.level e) (N.strand ρ) (N.framing ρ)
        (RibbonGraphB.level e) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 hget
  have hi' : i < (N.graph.legs c₀ top).length := (h.legs top).length_eq ▸ hi
  obtain ⟨h1, h2, h3⟩ := (h.legs top).get hi hi'
  simp only [List.get_eq_getElem, he] at h1 h2 h3
  refine ⟨((N.graph.legs c₀ top)[i]).1, List.getElem?_eq_some_iff.2 ⟨hi', ?_⟩, h2, ?_⟩
  · exact Prod.ext rfl h1.symm
  · rw [← h1] at h3
    exact h3

end

/-- The network `H` is the splice along the fringe of the network `K₁` drawn along `G₁` and the
outer part `K` for `G`. -/
structure IsFringeSplice (P : Model D) (G₁ V₁ E₁ : Set X.carrier)
    (disc₁ : X.carrier → Net.Disc X.carrier) (G V E : Set X.carrier)
    (disc : X.carrier → Net.Disc X.carrier) (t : X.Bulk → ℝ → ℝ) (ε : ℝ) (K₁ K H : Network X) :
    Prop where
  fringe : IsFringe P K₁ ε
  drawn : IsDrawnAlong P G₁ V₁ E₁ disc₁ K₁
  outer : IsOuterPart P G V E disc t ε K₁ K
  division : IsDivision (markSet X) G V E
  splice : Network.IsSplice (P.inside ε) K₁ K H

namespace IsFringeSplice

variable {P : Model D} {G₁ V₁ E₁ G V E : Set X.carrier}
  {disc₁ disc : X.carrier → Net.Disc X.carrier} {t : X.Bulk → ℝ → ℝ} {ε : ℝ} {K₁ K H : Network X}
  (S : IsFringeSplice P G₁ V₁ E₁ disc₁ G V E disc t ε K₁ K H)
include S

/-- The coupons of a splice along the fringe are copies of zone coupons or of outer ones. -/
theorem coupon_cases (c : Fin H.graph.coupons) :
    (H.plaque c '' RibbonGraphB.unitSquare ⊆ P.zones ∧ ∃ c₀, Network.IsCopy H c K₁ c₀) ∨
      (Disjoint (H.plaque c '' RibbonGraphB.unitSquare) (closure (P.inside ε)) ∧
        ∃ c₀, Network.IsCopy H c K c₀) := by
  refine (S.splice.coupon c).imp ?_ id
  rintro ⟨hsub, c₀, hc⟩
  refine ⟨?_, c₀, hc⟩
  rw [hc.plaque] at hsub ⊢
  refine (S.fringe.coupon c₀).resolve_right fun hd => ?_
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by simp [RibbonGraphB.unitSquare]
  exact disjoint_left.1 hd (mem_image_of_mem _ hq) (subset_closure (hsub (mem_image_of_mem _ hq)))

/-- The coupons at the line or below are copies of those of the outer part. -/
theorem copy_of_leg {c : Fin H.graph.coupons} {top e : Bool} {r : Fin H.graph.ribbons}
    (h : (r, e) ∈ H.graph.legs c top)
    (hd : ∀ c₀, Network.IsCopy H c K₁ c₀ → ∀ ρ,
      H.strand r (RibbonGraphB.level e) = K₁.strand ρ (RibbonGraphB.level e) →
      (ρ, e) ∈ K₁.graph.legs c₀ top → P.depth (K₁.strand ρ (RibbonGraphB.level e)).1 ≤ 1) :
    ∃ c₀, Network.IsCopy H c K c₀ := by
  rcases S.coupon_cases c with ⟨hsub, c₀, hc⟩ | ⟨-, h'⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨ρ, hρ, -, hsame⟩ := hc.exists_getElem? hi
    obtain ⟨x, hx, hp⟩ := H.leg_point h
    obtain ⟨b, hb⟩ := mem_iUnion.1
      (hsub (mem_image_of_mem _ (Network.mk_level_mem_unitSquare hx top)))
    have hle := hd c₀ hc ρ hsame.1 (List.mem_of_getElem? hρ)
    rw [← hsame.1, hp] at hle
    exact absurd hle (not_le.2
      (P.one_lt_depth_of_mem_zone ((P.zone b).openPart_subset_carrier hb)))
  · exact h'

theorem bulkPt_mem_union (b : X.Bulk) : X.bulkPt b ∈ V ∪ E :=
  Or.inl (S.division.marks (Or.inl (mem_range_self b)))

theorem ring_subset_push {b : X.Bulk} {y : X.carrier}
    (hy : y ∈ P.ring b (Iic ((P.zone b).radius + ε))) :
    y ∈ P.push '' (disc (X.bulkPt b)).openPart :=
  S.outer.ring_subset b hy

/-- Only the disc of its insertion reaches a ring. -/
theorem eq_bulkPt {q : X.carrier} (hq : q ∈ V ∪ E) {b : X.Bulk} {y : X.carrier}
    (hy : y ∈ P.ring b (Iic ((P.zone b).radius + ε))) (h : y ∈ P.reach (disc q).carrier) :
    q = X.bulkPt b := by
  by_contra hne
  exact disjoint_left.1 (P.disjoint_reach (S.outer.apart q hq _ (S.bulkPt_mem_union b) hne)) h
    (P.reach_mono (disc _).openPart_subset_carrier (Or.inl (S.ring_subset_push hy)))

/-- An outside point of a ribbon determines the source of the ribbon. -/
theorem exists_spliced_of_eq {r : Fin H.graph.ribbons} {r' : Fin K.graph.ribbons} {τ s : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hout : (K.strand r' s).1 ∉ P.inside ε)
    (e : H.strand r τ = K.strand r' s) :
    ∃ a b σ, H.colouring.ribbon r = K.colouring.ribbon r' ∧
      Network.IsSplicedStrand K₁ K (P.inside ε) r' (H.strand r) (H.framing r) a b σ ∧
      τ ∈ Icc a b ∧ σ τ = s := by
  rcases S.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r'', a, b, σ, hcol, hsp⟩
  · refine absurd ?_ (eq_empty_iff_forall_notMem.1 hT τ)
    exact ⟨hτ, by rw [← e1, e]; exact hout⟩
  · have hm : τ ∈ Icc a b := (hsp.outside τ hτ).1 (by rw [e]; exact hout)
    obtain ⟨rfl, h⟩ := K.strand_injective r'' r' (σ τ) (hsp.mem_outsideTimes hm).1 s hs
      ((hsp.same τ hm).1.symm.trans e)
    exact ⟨a, b, σ, hcol, hsp, hm, h⟩

section

variable {r' : Fin K.graph.ribbons} {f : ℝ → X.carrier × ℝ}
  {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {a b : ℝ} {σ : ℝ → ℝ}
  (hs : Network.IsSplicedStrand K₁ K (P.inside ε) r' f ν a b σ)
include hs

/-- Where the outer ribbon ends outside, the spliced one ends with it. -/
theorem level_eq {e : Bool} (hout : (K.strand r' (RibbonGraphB.level e)).1 ∉ P.inside ε) :
    RibbonGraphB.level e ∈ Icc a b ∧ σ (RibbonGraphB.level e) = RibbonGraphB.level e ∧
      f (RibbonGraphB.level e) = K.strand r' (RibbonGraphB.level e) := by
  have hm : RibbonGraphB.level e ∈ Icc (σ a) (σ b) :=
    hs.range ▸ ⟨Network.level_mem_Icc e, hout⟩
  have hI := (hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)).1
  have hI' := (hs.mem_outsideTimes (right_mem_Icc.2 hs.lt.le)).1
  have hO := P.isOpen_inside ε
  cases e
  · have h0 : σ a = 0 := le_antisymm (by simpa [RibbonGraphB.level] using hm.1) hI.1
    obtain rfl := (hs.start_iff S.outer.spliceable S.fringe.spliceable hO).2 h0
    refine ⟨by simp [RibbonGraphB.level, hs.lt.le], by simpa [RibbonGraphB.level] using h0, ?_⟩
    have := (hs.same 0 (left_mem_Icc.2 hs.lt.le)).1
    rw [h0] at this
    simpa [RibbonGraphB.level] using this
  · have h1 : σ b = 1 := le_antisymm hI'.2 (by simpa [RibbonGraphB.level] using hm.2)
    obtain rfl := (hs.finish_iff S.outer.spliceable S.fringe.spliceable hO).2 h1
    refine ⟨by simp [RibbonGraphB.level, hs.lt.le], by simpa [RibbonGraphB.level] using h1, ?_⟩
    have := (hs.same 1 (right_mem_Icc.2 hs.lt.le)).1
    rw [h1] at this
    simpa [RibbonGraphB.level] using this

/-- The continuation after the ribbon runs in a ring. -/
theorem exit_ring (hb : b < 1) : ∃ i, ∀ τ ∈ Icc b 1,
    (f τ).1 ∈ P.ring i (Iic ((P.zone i).radius + ε)) := by
  have hsub : Icc b 1 ⊆ Icc 0 1 := Icc_subset_Icc (hs.nonneg.trans hs.lt.le) le_rfl
  have hbI := hsub (left_mem_Icc.2 hb.le)
  set T := (fun τ => (f τ).1) '' Ioc b 1 with hTdef
  have hcl : ∀ τ ∈ Icc b 1, (f τ).1 ∈ closure T := fun τ hτ =>
    ((hs.continuousOn_fst τ (hsub hτ)).mono (Ioc_subset_Icc_self.trans hsub)).mem_closure_image
      (by rw [closure_Ioc hb.ne]; exact hτ)
  rcases S.fringe.inside_cases (S := T)
    (isPreconnected_Ioc.image _ (hs.continuousOn_fst.mono (Ioc_subset_Icc_self.trans hsub)))
    (by rintro _ ⟨τ, hτ, rfl⟩; exact hs.mem_of_mem_Ioc hτ) with h | ⟨i, h⟩
  · exfalso
    have hle : P.depth (f b).1 ≤ 1 / 2 + ε := closure_minimal (t := {x | P.depth x ≤ 1 / 2 + ε})
      (fun y hy => (h y hy).le) (isClosed_le P.continuous_depth continuous_const)
      (hcl b (left_mem_Icc.2 hb.le))
    have hge : 1 / 2 + ε ≤ P.depth (f b).1 := not_lt.1 fun h' =>
      hs.notMem_of_mem_Icc (right_mem_Icc.2 hs.lt.le) (Or.inl h')
    obtain ⟨ρ, π, -, hπm, -, hπ1, hπb, hπle, hπs⟩ := hs.exit hb
    have he : (f b).1 = (K₁.strand ρ (π b)).1 :=
      congrArg Prod.fst (hπs b (left_mem_Icc.2 hb.le)).1
    rw [he] at hle hge
    have hlt : P.depth (K₁.strand ρ (π b)).1 < 1 := by
      linarith [S.fringe.small, S.fringe.pos]
    obtain ⟨i, hi, -⟩ := S.drawn.strand_leg hπb.1 (by linarith [S.fringe.pos]) hlt
    have h1 : (1 : ℝ) ≤ π b :=
      hπle ⟨right_mem_Icc.2 zero_le_one, S.fringe.leg_out S.drawn hi⟩
    have := hπm (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le) hb
    rw [hπ1] at this
    linarith
  · exact ⟨i, fun τ hτ => S.fringe.closure_ring_subset i (closure_mono h (hcl τ hτ))⟩

/-- The continuation before the ribbon runs in a ring, or up the line of a boundary field. -/
theorem entry_cases (ha : 0 < a) :
    (∃ i, ∀ τ ∈ Icc 0 a, (f τ).1 ∈ P.ring i (Iic ((P.zone i).radius + ε))) ∨
      ∃ i, K.IsBoundaryLeg i r' ∧ P.proj (f a).1 = X.bdryPt i ∧
        P.depth (f a).1 = 1 / 2 + ε ∧ ∀ τ ∈ Icc 0 a, P.depth (f τ).1 ≤ 1 / 2 + ε := by
  have haI : a ≤ 1 := hs.lt.le.trans hs.le_one
  have hsub : Icc (0 : ℝ) a ⊆ Icc 0 1 := Icc_subset_Icc le_rfl haI
  set T := (fun τ => (f τ).1) '' Ico 0 a with hTdef
  have hcl : ∀ τ ∈ Icc 0 a, (f τ).1 ∈ closure T := fun τ hτ =>
    ((hs.continuousOn_fst τ (hsub hτ)).mono (Ico_subset_Icc_self.trans hsub)).mem_closure_image
      (by rw [closure_Ico ha.ne]; exact hτ)
  rcases S.fringe.inside_cases (S := T)
    (isPreconnected_Ico.image _ (hs.continuousOn_fst.mono (Ico_subset_Icc_self.trans hsub)))
    (by rintro _ ⟨τ, hτ, rfl⟩; exact hs.mem_of_mem_Ico hτ) with h | ⟨i, h⟩
  · have hle : ∀ τ ∈ Icc 0 a, P.depth (f τ).1 ≤ 1 / 2 + ε := fun τ hτ =>
      closure_minimal (t := {x | P.depth x ≤ 1 / 2 + ε}) (fun y hy => (h y hy).le)
        (isClosed_le P.continuous_depth continuous_const) (hcl τ hτ)
    have hout := hs.notMem_of_mem_Icc (left_mem_Icc.2 hs.lt.le)
    have hd : P.depth (f a).1 = 1 / 2 + ε :=
      le_antisymm (hle a (right_mem_Icc.2 ha.le)) (not_lt.1 fun h' => hout (Or.inl h'))
    have hlt : P.depth (f a).1 < 1 := by linarith [S.fringe.small, S.fringe.pos]
    have he : (f a).1 = (K.strand r' (σ a)).1 :=
      congrArg Prod.fst (hs.same a (left_mem_Icc.2 hs.lt.le)).1
    obtain ⟨i, hi, hp⟩ := S.outer.planar.outer r' (σ a)
      (hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)).1
      (he ▸ P.mem_reach_compl_zones (by linarith [S.fringe.pos]) (P.notMem_zones_of_depth_lt hlt))
      (he ▸ hlt)
    exact Or.inr ⟨i, hi, he ▸ hp, hd, hle⟩
  · exact Or.inl ⟨i, fun τ hτ => S.fringe.closure_ring_subset i (closure_mono h (hcl τ hτ))⟩

/-- **The continuation of a ribbon which is no leg of a boundary field** runs in the rings of the
points where it starts and ends. -/
theorem clamp_cases (hleg : ∀ i, ¬ K.IsBoundaryLeg i r') {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    τ ∈ Icc a b ∨ ∃ i, (f τ).1 ∈ P.ring i (Iic ((P.zone i).radius + ε)) ∧
      (f (max a (min τ b))).1 ∈ P.ring i (Iic ((P.zone i).radius + ε)) := by
  rcases lt_or_ge τ a with h | h
  · rcases S.entry_cases hs (hτ.1.trans_lt h) with ⟨i, hi⟩ | ⟨i, hi, -⟩
    · refine Or.inr ⟨i, hi τ ⟨hτ.1, h.le⟩, ?_⟩
      rw [min_eq_left (h.le.trans hs.lt.le), max_eq_left h.le]
      exact hi a (right_mem_Icc.2 hs.nonneg)
    · exact absurd hi (hleg i)
  rcases lt_or_ge b τ with h' | h'
  · obtain ⟨i, hi⟩ := S.exit_ring hs (h'.trans_le hτ.2)
    refine Or.inr ⟨i, hi τ ⟨h'.le, hτ.2⟩, ?_⟩
    rw [min_eq_right h'.le, max_eq_right hs.lt.le]
    exact hi b (left_mem_Icc.2 hs.le_one)
  · exact Or.inl ⟨h, h'⟩

/-- **The ribbon of a boundary field** comes up its line and ends outside. -/
theorem leg_ribbon {i : X.Bdry} (hi : K.IsBoundaryLeg i r') :
    f 1 = K.strand r' 1 ∧ b = 1 ∧ StrictMonoOn (fun τ => P.depth (f τ).1) (Icc 0 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, P.proj (f τ).1 = X.bdryPt i ∧ P.depth (f τ).1 < 1) ∧
      (0 < a → ∃ ρ, K₁.IsBoundaryLeg i ρ ∧ f 0 = K₁.strand ρ 0 ∧
        ∃ u ∈ Icc (0 : ℝ) 1, P.depth (K₁.strand ρ u).1 = 1 / 2 + ε) := by
  have hlt := S.outer.leg_depth i r' hi
  have hout : (K.strand r' 1).1 ∉ P.inside ε := by
    obtain ⟨c₀, -, hget⟩ := hi
    exact S.outer.end_out (List.mem_of_getElem? hget)
  obtain ⟨h1I, hσ1, he1⟩ := S.level_eq hs (e := true) hout
  simp only [RibbonGraphB.level, if_true] at h1I hσ1 he1
  have hb : b = 1 := le_antisymm hs.le_one h1I.2
  subst hb
  obtain ⟨hmono, hproj⟩ := S.outer.leg_line i r' hi
  have hI : ∀ τ ∈ Icc a 1, σ τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => (hs.mem_outsideTimes hτ).1
  have hmid : StrictMonoOn (fun τ => P.depth (f τ).1) (Icc a 1) :=
    (hmono.comp hs.strictMono hI).congr fun τ hτ =>
      show P.depth (K.strand r' (σ τ)).1 = P.depth (f τ).1 by rw [(hs.same τ hτ).1]
  have hmid' : ∀ τ ∈ Icc a 1, P.proj (f τ).1 = X.bdryPt i ∧ P.depth (f τ).1 < 1 := fun τ hτ => by
    rw [(hs.same τ hτ).1]
    exact ⟨hproj _ (hI τ hτ), hlt _ (hI τ hτ)⟩
  rcases eq_or_lt_of_le hs.nonneg with ha | ha
  · subst ha
    exact ⟨he1, rfl, hmid, hmid', fun h => absurd h (lt_irrefl 0)⟩
  rcases S.entry_cases hs ha with ⟨j, hj⟩ | ⟨j, -, -, hd, hle⟩
  · have := S.fringe.one_lt_depth_of_mem_ring (hj a (right_mem_Icc.2 ha.le))
    linarith [(hmid' a (left_mem_Icc.2 hs.lt.le)).2]
  obtain ⟨ρ, π, -, hπm, -, hπ0, hπa, -, hπs⟩ := hs.entry ha
  have hπI : ∀ τ ∈ Icc 0 a, π τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨hπ0 ▸ hπm.monotoneOn (left_mem_Icc.2 ha.le) hτ hτ.1,
      (hπm.monotoneOn hτ (right_mem_Icc.2 ha.le) hτ.2).trans hπa.1.2⟩
  have he : (f a).1 = (K₁.strand ρ (π a)).1 :=
    congrArg Prod.fst (hπs a (right_mem_Icc.2 ha.le)).1
  have hsm : P.depth (f a).1 < 1 := by linarith [S.fringe.small, S.fringe.pos]
  obtain ⟨i', hi', hp'⟩ := S.drawn.strand_leg hπa.1 (he ▸ by linarith [S.fringe.pos]) (he ▸ hsm)
  obtain rfl : i' = i := X.bdryPt_injective
    (hp'.symm.trans ((congrArg P.proj he.symm).trans (hmid' a (left_mem_Icc.2 hs.lt.le)).1))
  obtain ⟨hmono₁, hproj₁⟩ := S.drawn.leg_line i' ρ hi'
  refine ⟨he1, rfl, ?_, fun τ hτ => ?_, fun _ => ⟨ρ, hi', ?_, π a, hπa.1, he ▸ hd⟩⟩
  · rw [← Icc_union_Icc_eq_Icc ha.le hs.lt.le]
    refine StrictMonoOn.union (c := a) ?_ hmid (isGreatest_Icc ha.le) (isLeast_Icc hs.lt.le)
    exact (hmono₁.comp hπm hπI).congr fun τ hτ =>
      show P.depth (K₁.strand ρ (π τ)).1 = P.depth (f τ).1 by rw [(hπs τ hτ).1]
  · rcases le_or_gt τ a with h | h
    · refine ⟨?_, by linarith [hle τ ⟨hτ.1, h⟩, S.fringe.small, S.fringe.pos]⟩
      rw [(hπs τ ⟨hτ.1, h⟩).1]
      exact hproj₁ _ (hπI τ ⟨hτ.1, h⟩)
    · exact hmid' τ ⟨h.le, hτ.2⟩
  · rw [(hπs 0 (left_mem_Icc.2 ha.le)).1, hπ0]

end

end IsFringeSplice

end DefectTQFT.FRS

end
