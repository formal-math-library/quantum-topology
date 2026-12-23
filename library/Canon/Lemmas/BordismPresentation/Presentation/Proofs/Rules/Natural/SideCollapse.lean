/-
A map of a handle which exchanges the components of the feet exchanges the sides of the belt.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Discs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Belts

/-!
# The sides of a belt under an exchange of the feet

Let a handle of index one join the components of its two feet, neither simply connected, and let
diffeomorphisms `f` and `g` of the ends commute with it, `f` exchanging the two components.
Collapsing one side onto the component of its foot shows that no map homotopic to `g` keeps the
other side.

## Main definitions

* `BordismPresentation.Handle.beltSide`: the closed side of the belt at a foot.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.isPreconnected_beltSide_diff`: the sides.
* `BordismPresentation.Handle.IsHandlePieces.exists_apply_notMem_beltSide`: the crossing.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Handle

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}

variable (W d e h) in
/-- The closed side of the belt at the foot `i`: the outgoing points of the top over its component
and of the half of the solid cylinder next to it. -/
def beltSide (i : Bool) : Set M.carrier :=
  W.outEnd ⁻¹' ((fun x => e (x, 1)) '' connectedComponent (d i 0) ∪
    h '' {q | |(q.1 : ℝ) - endPoint i| ≤ 1 / 2})

variable (H : IsHandlePieces W d e h) (hsep : ∀ i, d (!i) 0 ∉ connectedComponent (d i 0))
include H

/-- A foot lies in the component of its centre. -/
theorem IsHandlePieces.foot_mem (i : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    d i v ∈ connectedComponent (d i 0) :=
  (isPreconnected_range
    (H.disc.isLocalDiffeomorph i).contMDiff.continuous).subset_connectedComponent
    (mem_range_self 0) (mem_range_self v)

/-- The sides are closed. -/
theorem IsHandlePieces.isClosed_beltSide (i : Bool) : IsClosed (beltSide W d e h i) :=
  ((((isClosed_connectedComponent).isCompact.image
    (H.cylinder.continuous.comp (Continuous.prodMk_left 1))).isClosed).union
    (((isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs
      continuous_const).isCompact.image H.continuous).isClosed)).preimage W.outEnd.continuous

include hsep

/-- The sides meet in the belt. -/
theorem IsHandlePieces.beltSide_inter {γ : C(Circle, M.carrier)}
    (hγ : ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    (i : Bool) : beltSide W d e h i ∩ beltSide W d e h (!i) = range γ := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, hy'⟩
    have hfoot : ∀ {j x} {q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1},
        x ∈ connectedComponent (d j 0) → h q = e (x, 1) →
          |(q.1 : ℝ) - endPoint (!j)| ≤ 1 / 2 → False := fun {j x q} hx he hq => by
      obtain ⟨k, hk, hk'⟩ := H.exists_foot he.symm
      rw [show x = d k q.2 from congrArg Prod.fst hk'] at hx
      have hkj : k = j := by
        by_contra hne
        obtain rfl : k = !j := by cases k <;> cases j <;> simp_all
        exact hsep j (connectedComponent_eq hx ▸ connectedComponent_eq (H.foot_mem (!j) q.2) ▸
          mem_connectedComponent)
      rw [hk, hkj] at hq
      cases j <;> norm_num [endPoint] at hq
    rcases hy with ⟨x, hx, he⟩ | ⟨q, hq, hqe⟩ <;> rcases hy' with ⟨x', hx', he'⟩ | ⟨q', hq', hqe'⟩
    · obtain rfl : x = x' := congrArg Prod.fst (H.cylinder.injective (he.trans he'.symm))
      exact absurd (connectedComponent_eq hx ▸ connectedComponent_eq hx' ▸ mem_connectedComponent)
        (hsep i)
    · exact (hfoot hx (hqe'.trans he.symm) hq').elim
    · exact (hfoot hx' (hqe.trans he'.symm) (by rwa [Bool.not_not])).elim
    · obtain rfl : q = q' := H.injective (hqe.trans hqe'.symm)
      have ht : (q.1 : ℝ) = 1 / 2 := by
        rw [mem_ofPred_eq, abs_le] at hq hq'
        cases i <;> norm_num [endPoint] at hq hq' <;> linarith
      obtain ⟨t, z⟩ := q
      obtain ⟨u, rfl⟩ := StandardPiece.exists_discBoundary_eq z
        ((H.mem_range_outEnd_iff (t, z)).1 ⟨y, hqe.symm⟩)
      obtain rfl : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      exact ⟨u, injective_outEnd W ((hγ u).trans hqe)⟩
  · rintro _ ⟨u, rfl⟩
    have : ∀ j : Bool, γ u ∈ beltSide W d e h j := fun j => .inr
      ⟨_, by cases j <;> norm_num [endPoint], (hγ u).symm⟩
    exact ⟨this i, this _⟩

omit hsep in
/-- A point of the component of the belt lies on one of the sides. -/
theorem IsHandlePieces.mem_beltSide_of_mem_connectedComponent {γ : C(Circle, M.carrier)}
    (hγ : ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    {y : M.carrier} (hy : y ∈ connectedComponent (γ 1)) :
    y ∈ beltSide W d e h false ∪ beltSide W d e h true := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  set rest : Set L.carrier := (connectedComponent (d false 0) ∪ connectedComponent (d true 0))ᶜ
  set Q : Set M.carrier := W.outEnd ⁻¹' ((fun x => e (x, 1)) '' rest)
  have hQ : IsClosed Q :=
    ((((isOpen_connectedComponent).union isOpen_connectedComponent).isClosed_compl.isCompact.image
      (H.cylinder.continuous.comp (Continuous.prodMk_left 1))).isClosed).preimage
        W.outEnd.continuous
  have hdis : ∀ z ∈ Q, ∀ i, z ∉ beltSide W d e h i := by
    rintro z ⟨x, hx, he⟩ i (⟨x', hx', he'⟩ | ⟨q, -, hq⟩)
    · obtain rfl : x = x' := congrArg Prod.fst (H.cylinder.injective (he.trans he'.symm))
      cases i
      exacts [hx (.inl hx'), hx (.inr hx')]
    · obtain ⟨k, -, hk⟩ := H.exists_foot (he.trans hq.symm)
      have := H.foot_mem k q.2
      rw [← show x = d k q.2 from congrArg Prod.fst hk] at this
      cases k
      exacts [hx (.inl this), hx (.inr this)]
  have hcov : ∀ z, z ∈ Q ∨ z ∈ beltSide W d e h false ∪ beltSide W d e h true := fun z => by
    rcases (H.cover.symm ▸ mem_univ (W.outEnd z) : W.outEnd z ∈ range e ∪ range h) with
      ⟨⟨x, t⟩, hx⟩ | ⟨q, hq⟩
    · obtain rfl : t = 1 := H.eq_one_of_outEnd hx.symm
      by_cases h0 : x ∈ connectedComponent (d false 0)
      · exact .inr (.inl (.inl ⟨x, h0, hx⟩))
      by_cases h1 : x ∈ connectedComponent (d true 0)
      · exact .inr (.inr (.inl ⟨x, h1, hx⟩))
      exact .inl ⟨x, fun hm => hm.elim h0 h1, hx⟩
    · rcases le_total (q.1 : ℝ) (1 / 2) with ht | ht
      · refine .inr (.inl (.inr ⟨q, ?_, hq⟩))
        simpa [endPoint, abs_of_nonneg q.1.2.1] using ht
      · refine .inr (.inr (.inr ⟨q, ?_, hq⟩))
        rw [mem_ofPred_eq, endPoint_true, Icc.coe_one, abs_of_nonpos (sub_nonpos.2 q.1.2.2)]
        linarith
  by_contra hy'
  have hc : IsClopen Q := by
    refine ⟨hQ, ?_⟩
    rw [show Q = (beltSide W d e h false ∪ beltSide W d e h true)ᶜ from Set.ext fun z =>
      ⟨fun hz hz' => hz'.elim (hdis z hz false) (hdis z hz true),
        fun hz => (hcov z).resolve_right hz⟩]
    exact ((H.isClosed_beltSide false).union (H.isClosed_beltSide true)).isOpen_compl
  have hγQ := hc.connectedComponent_subset ((hcov y).resolve_right hy')
  refine hdis _ (hγQ ((connectedComponent_eq hy) ▸ mem_connectedComponent)) false
    (.inr ⟨_, ?_, (hγ 1).symm⟩)
  norm_num [endPoint]

omit hsep in
/-- A side off the belt is preconnected. -/
theorem IsHandlePieces.isPreconnected_beltSide_diff {γ : C(Circle, M.carrier)}
    (hγ : ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    (hsep : ∀ i, d (!i) 0 ∉ connectedComponent (d i 0)) (i : Bool) :
    _root_.IsPreconnected (beltSide W d e h i \ range γ) ∧
      (beltSide W d e h i \ range γ).Nonempty := by
  have hdc : ∀ j, Continuous (d j) := fun j => (H.disc.isLocalDiffeomorph j).contMDiff.continuous
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding
  -- the top over the component off the open foot
  set O : Set L.carrier := connectedComponent (d i 0) \ d i '' closedBall 0 1
  set O' : Set L.carrier := connectedComponent (d i 0) \ d i '' ball 0 1
  have hO : _root_.IsPreconnected O := by
    simpa [O, iUnion_const] using (isPreconnected_component_diff_discs ({()} : Finset Unit)
      (d := fun _ => d i) (fun _ => H.disc.isLocalDiffeomorph i)
      (fun _ => H.disc.injective.comp (Prod.mk_right_injective i))
      (fun a b hab => absurd (Subsingleton.elim a b) hab) (d i 0)).2
  have hO' : _root_.IsPreconnected O' := by
    refine hO.subset_closure (sdiff_subset_sdiff_right (image_mono ball_subset_closedBall))
      fun x hx => ?_
    by_cases hf : x ∈ d i '' closedBall 0 1
    · obtain ⟨v, hv, rfl⟩ := hf
      have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun hlt => hx.2 ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)
      refine mem_closure_of_tendsto (f := fun n : ℕ => d i ((1 + 1 / ((n : ℝ) + 1)) • v))
        (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun n => ⟨H.foot_mem i _, ?_⟩)
      · have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).smul_const v
        rw [add_zero, one_smul] at h1
        exact ((hdc i).tendsto v).comp h1
      · rintro ⟨w, hw, hwe⟩
        obtain rfl : w = (1 + 1 / ((n : ℝ) + 1)) • v := congrArg Prod.snd
          (H.disc.injective (a₁ := (i, w)) (a₂ := (i, (1 + 1 / ((n : ℝ) + 1)) • v)) hwe)
        rw [mem_closedBall_zero_iff, norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_le] at hw
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [hw.2]
    · exact subset_closure ⟨hx.1, hf⟩
  have hO'out : (fun x => e (x, 1)) '' O' ⊆ range W.outEnd := by
    rintro _ ⟨x, hx, rfl⟩
    refine H.mem_range_outEnd_top fun j v hv hjx => ?_
    by_cases hj : j = i
    · subst hj
      exact hx.2 ⟨v, mem_ball_zero_iff.2 hv, hjx⟩
    · obtain rfl : j = !i := by cases i <;> cases j <;> simp_all
      have h1 := connectedComponent_eq (hjx ▸ hx.1 : d (!i) v ∈ connectedComponent (d i 0))
      rw [← connectedComponent_eq (H.foot_mem (!i) v)] at h1
      exact hsep i (h1 ▸ mem_connectedComponent)
  -- the open half of the tube
  let J : Set I := {t | |(t : ℝ) - endPoint i| < 1 / 2}
  have hJ : _root_.IsPreconnected J := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 (OrdConnected.isPreconnected ?_)
    constructor
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ r hr
    refine ⟨⟨r, a.2.1.trans hr.1, hr.2.trans b.2.2⟩, ?_, rfl⟩
    simp only [J, mem_ofPred_eq, abs_lt] at ha hb ⊢
    constructor <;> linarith [hr.1, hr.2]
  set T : Set W.carrier := (fun p : I × Circle => h (p.1, Surgery.discBoundary p.2)) '' (J ×ˢ univ)
  have hdb : Continuous fun u : Circle => Surgery.discBoundary u :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk _
  have hT : _root_.IsPreconnected T := (hJ.prod isPreconnected_univ).image _
    (H.continuous.comp (continuous_fst.prodMk (hdb.comp continuous_snd))).continuousOn
  have hend : endPoint i ∈ J := by simp [J]
  have hU : _root_.IsPreconnected ((fun x => e (x, 1)) '' O' ∪ T) := by
    refine (hO'.image _ (H.cylinder.continuous.comp (Continuous.prodMk_left 1)).continuousOn).union
      (h (endPoint i, Surgery.discBoundary 1)) ?_ ⟨(endPoint i, 1), ⟨hend, mem_univ _⟩, rfl⟩ hT
    refine ⟨d i (Surgery.discBoundary (1 : Circle)), ⟨H.foot_mem i _, ?_⟩, (H.apply_end i _).symm⟩
    rintro ⟨w, hw, hwe⟩
    obtain rfl : w = Surgery.discBoundary (1 : Circle) := congrArg Prod.snd (H.disc.injective
      (a₁ := (i, w)) (a₂ := (i, (Surgery.discBoundary (1 : Circle) : EuclideanSpace ℝ (Fin 2))))
        hwe)
    rw [mem_ball_zero_iff] at hw
    exact absurd ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe 1)) hw.ne
  have hout : (fun x => e (x, 1)) '' O' ∪ T ⊆ range W.outEnd := union_subset hO'out (by
    rintro _ ⟨⟨t, u⟩, -, rfl⟩
    exact (H.mem_range_outEnd_iff _).2 ((LinearIsometryEquiv.norm_map _ _).trans
      (Circle.norm_coe u)))
  have hkey : beltSide W d e h i \ range γ =
      W.outEnd ⁻¹' ((fun x => e (x, 1)) '' O' ∪ T) := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨⟨x, hx, he⟩ | ⟨q, hq, hqe⟩, hyγ⟩
      · refine .inl ⟨x, ⟨hx, ?_⟩, he⟩
        rintro ⟨v, hv, rfl⟩
        have hb := mem_ball_zero_iff.1 hv
        have hz : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ball_subset_closedBall hv
        exact hb.ne ((H.mem_range_outEnd_iff (endPoint i, ⟨v, hz⟩)).1
          ⟨y, (H.apply_end i ⟨v, hz⟩).trans he |>.symm⟩)
      · obtain ⟨t, z⟩ := q
        obtain ⟨u, rfl⟩ := StandardPiece.exists_discBoundary_eq z
          ((H.mem_range_outEnd_iff (t, z)).1 ⟨y, hqe.symm⟩)
        refine .inr ⟨(t, u), ⟨show |(t : ℝ) - endPoint i| < 1 / 2 from lt_of_le_of_ne hq fun heq =>
          hyγ ⟨u, ?_⟩, mem_univ _⟩, hqe⟩
        have ht : (t : ℝ) = 1 / 2 := by
          have := t.2.1
          have := t.2.2
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 heq with h' | h' <;>
            cases i <;> norm_num [endPoint] at h' <;> linarith
        obtain rfl : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
        exact injective_outEnd W ((hγ u).trans hqe)
    · rintro y (⟨x, hx, he⟩ | ⟨⟨t, u⟩, ⟨ht, -⟩, hte⟩)
      · refine ⟨.inl ⟨x, hx.1, he⟩, fun ⟨u, hu⟩ => ?_⟩
        obtain ⟨k, hk, -⟩ := H.exists_foot (he.trans ((congrArg W.outEnd hu).symm.trans (hγ u)))
        cases k <;> simp [Subtype.ext_iff] at hk
      · refine ⟨.inr ⟨_, (show |(t : ℝ) - endPoint i| < 1 / 2 from ht).le, hte⟩, fun ⟨u', hu⟩ => ?_⟩
        have := congrArg Prod.fst (H.injective ((hγ u').symm.trans
          ((congrArg W.outEnd hu).trans hte.symm)))
        have ht' : |(t : ℝ) - endPoint i| < 1 / 2 := ht
        rw [show (t : ℝ) = 1 / 2 from (congrArg Subtype.val this).symm] at ht'
        cases i <;> norm_num [endPoint] at ht'
  rw [hkey]
  refine ⟨o.isInducing.isPreconnected_image.1 ?_, ?_⟩
  · rwa [image_preimage_eq_of_subset hout]
  · obtain ⟨y, hy⟩ := hout (.inr ⟨(endPoint i, 1), ⟨hend, mem_univ _⟩, rfl⟩)
    exact ⟨y, .inr ⟨(endPoint i, 1), ⟨hend, mem_univ _⟩, hy.symm⟩⟩

/-- **An exchange of the feet exchanges the sides.**  If `f` and `g` commute with the handle, `f`
exchanges the components of the feet and these are not simply connected, no map homotopic to `g`
keeps a side. -/
theorem IsHandlePieces.exists_apply_notMem_beltSide
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M.orientation.Preserves M.orientation g}
    (hc : CategoryStruct.comp (X := L) (Y := M) (Z := M) (Hom.mk W) (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := L) (Y := L) (Z := M) (Hom.ofDiffeo f hf) (Hom.mk W))
    (hfx : ∀ i, f (d i 0) ∈ connectedComponent (d (!i) 0))
    (hne : ∀ i, ∀ x ∈ connectedComponent (d i 0),
      ∃ q : Path x x, ¬ q.Homotopic (Path.refl x))
    (g' : C(M.carrier, M.carrier))
    (hg' : (g.toHomeomorph : C(M.carrier, M.carrier)).Homotopic g') (i : Bool) :
    ∃ y ∈ beltSide W d e h i, g' y ∉ beltSide W d e h i := by
  by_contra hkeep
  push Not at hkeep
  obtain ⟨j, rfl⟩ : ∃ j, i = !j := ⟨!i, (Bool.not_not i).symm⟩
  obtain ⟨ψ, hψi, hψo⟩ := exists_map_of_comm hc
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have hdc : Continuous (d j) := (H.disc.isLocalDiffeomorph j).contMDiff.continuous
  classical
  -- the collapse onto the component of the foot `j`
  let a : L.carrier × I → L.carrier := fun p =>
    if p.1 ∈ connectedComponent (d j 0) then p.1 else d j 0
  let b : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier := fun q =>
    d j (max 0 (1 - 2 * |(q.1 : ℝ) - endPoint j|) • (q.2 : EuclideanSpace ℝ (Fin 2)))
  have hac : Continuous a := by
    have hclop : IsClopen (connectedComponent (d j 0)) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    refine continuous_if (fun p hp => absurd hp ?_) continuous_fst.continuousOn continuousOn_const
    exact (hclop.preimage (continuous_fst (Y := I))).frontier_eq.symm ▸ notMem_empty p
  have hbc : Continuous b := hdc.comp ((continuous_const.max (continuous_const.sub
    (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
      continuous_const).abs))).smul (continuous_subtype_val.comp continuous_snd))
  have hab : ∀ p q, e p = h q → a p = b q := fun p q he => by
    obtain ⟨t, z⟩ := q
    obtain ⟨k, rfl, rfl⟩ := H.exists_foot he
    rcases Bool.eq_or_eq_not k j with rfl | rfl
    · simp only [a, b, if_pos (H.foot_mem _ _)]
      cases k <;> simp [endPoint]
    · have hno : d (!j) z ∉ connectedComponent (d j 0) := fun hm => by
        have h1 := connectedComponent_eq hm
        rw [← connectedComponent_eq (H.foot_mem (!j) z)] at h1
        exact hsep j (h1 ▸ mem_connectedComponent)
      simp only [a, b, if_neg hno]
      cases j <;> norm_num [endPoint]
  let P := Sum.elim e h
  have hPc : Continuous P := H.cylinder.continuous.sumElim H.continuous
  have hPs : Surjective P := fun w => by
    rcases (H.cover.symm ▸ mem_univ w : w ∈ range e ∪ range h) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl p, rfl⟩, ⟨.inr q, rfl⟩]
  have hfac : (Sum.elim a b).FactorsThrough P := by
    rintro (p | p) (q | q) he <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at he
    · rw [H.cylinder.injective he]
    · exact hab p q he
    · exact (hab q p he.symm).symm
    · rw [H.injective he]
  have hU : ∀ s, extend P (Sum.elim a b) (fun _ => d j 0) (P s) = Sum.elim a b s :=
    hfac.extend_apply _
  let U : C(W.carrier, L.carrier) := ⟨extend P (Sum.elim a b) fun _ => d j 0,
    (hPc.isClosedMap.isQuotientMap hPc hPs).continuous_iff.2
      ((hac.sumElim hbc).congr fun s => (hU s).symm)⟩
  -- it is constant on the other side
  have hside : ∀ y ∈ beltSide W d e h (!j), U (W.outEnd y) = d j 0 := by
    rintro y (⟨x, hx, he⟩ | ⟨q, hq, hqe⟩)
    · rw [← he]
      refine (hU (.inl (x, 1))).trans (if_neg fun hm => hsep j ?_)
      exact connectedComponent_eq hm ▸ connectedComponent_eq hx ▸ mem_connectedComponent
    · rw [← hqe]
      refine (hU (.inr q)).trans ?_
      show d j _ = d j 0
      rw [mem_ofPred_eq, abs_le] at hq
      rw [max_eq_left, zero_smul]
      have := le_abs_self ((q.1 : ℝ) - endPoint j)
      have := neg_le_abs ((q.1 : ℝ) - endPoint j)
      cases j <;> norm_num [endPoint] at * <;> linarith
  -- the component of the other foot off the feet
  obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
  set Y := {x : L.carrier // x ∈ connectedComponent (d (!j) 0) ∧ x ∉ feet d}
  let ι : C(Y, L.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let T' : C(Y, M.carrier) :=
    ⟨fun x => T ⟨x.1, x.2.2⟩, hT.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hT' : ∀ x : Y, W.outEnd (T' x) = e (x.1, 1) := fun x => hTe _
  have h1 : (U.comp (W.outEnd.comp (g'.comp T'))) = ContinuousMap.const Y (d j 0) :=
    ContinuousMap.ext fun x => hside _ (hkeep _ (.inl ⟨x.1, x.2.1, (hT' x).symm⟩))
  have h2 : (W.outEnd.comp T').Homotopic (W.inEnd.comp ι) := ⟨{
    toFun := fun p => e (p.2.1, σ p.1)
    continuous_toFun := H.cylinder.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (unitInterval.continuous_symm.comp continuous_fst))
    map_zero_left := fun x => by simpa using (hT' x).symm
    map_one_left := fun x => by simpa [ι] using H.cylinder.apply_zero x.1 }⟩
  let fC : C(L.carrier, L.carrier) := f.toHomeomorph
  have h3 : U.comp (ψ.comp (W.inEnd.comp ι)) = fC.comp ι := ContinuousMap.ext fun x => by
    show U (ψ (W.inEnd x.1)) = f x.1
    rw [hψi, ← H.cylinder.apply_zero]
    refine (hU (.inl (f x.1, 0))).trans (if_pos ?_)
    have := (apply_mem_connectedComponent f.toHomeomorph).2 x.2.1
    rwa [show f.toHomeomorph (d (!j) 0) = f (d (!j) 0) from rfl,
      ← connectedComponent_eq (hfx (!j)), Bool.not_not] at this
  have h4 : (fC.comp ι).Homotopic (ContinuousMap.const Y (d j 0)) := by
    rw [← h3, ← h1]
    refine ((ContinuousMap.Homotopic.refl U).comp
      ((ContinuousMap.Homotopic.refl ψ).comp h2.symm)).trans ?_
    rw [show ψ.comp (W.outEnd.comp T') =
      W.outEnd.comp ((g.toHomeomorph : C(M.carrier, M.carrier)).comp T') from
        ContinuousMap.ext fun x => hψo _]
    exact (ContinuousMap.Homotopic.refl U).comp
      ((ContinuousMap.Homotopic.refl W.outEnd).comp (hg'.comp (.refl T')))
  obtain ⟨F⟩ : ι.Homotopic (ContinuousMap.const Y (f.symm (d j 0))) := by
    have := (ContinuousMap.Homotopic.refl
      (f.symm.toHomeomorph : C(L.carrier, L.carrier))).comp h4
    rwa [show (f.symm.toHomeomorph : C(L.carrier, L.carrier)).comp (fC.comp ι) = ι from
      ContinuousMap.ext fun x => f.symm_apply_apply x.1] at this
  -- every loop there is trivial
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_notMem_feet H.disc (d (!j) 0)
  obtain ⟨q, hq⟩ := hne (!j) x₀ hx₀
  obtain ⟨r, hr, hqr⟩ := exists_path_avoid_feet H.disc q hx₀' hx₀'
  have hrc : ∀ t, r t ∈ connectedComponent (d (!j) 0) := fun t => by
    rw [connectedComponent_eq hx₀]
    exact (isPreconnected_range r.continuous).subset_connectedComponent ⟨0, r.source⟩ ⟨t, rfl⟩
  let side : Path x₀ (f.symm (d j 0)) :=
    { toFun := fun s => F (s, ⟨x₀, hx₀, hx₀'⟩)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := F.apply_zero _
      target' := F.apply_one _ }
  have key := homotopic_of_square
    ⟨fun p : I × I => F (p.1, ⟨r p.2, hrc _, hr _⟩), F.continuous.comp
      (continuous_fst.prodMk ((r.continuous.comp continuous_snd).subtype_mk _))⟩
    (show F (0, _) = x₀ by rw [F.apply_zero]; exact r.source)
    (show F (0, _) = x₀ by rw [F.apply_zero]; exact r.target) r side (Path.refl _)
    (fun s => (F.apply_zero ⟨r s, hrc s, hr s⟩).symm)
    (fun t => congrArg (fun z => F (t, z)) (Subtype.ext r.source.symm))
    (fun t => congrArg (fun z => F (t, z)) (Subtype.ext r.target.symm))
    (fun s => (F.apply_one ⟨r s, hrc s, hr s⟩).symm)
  exact hq (hqr.trans (key.trans ((((Path.Homotopic.refl side).hcomp
    ⟨Path.Homotopy.reflTrans side.symm⟩)).trans ⟨(Path.Homotopy.reflTransSymm side).symm⟩)))

end BordismPresentation.Handle
