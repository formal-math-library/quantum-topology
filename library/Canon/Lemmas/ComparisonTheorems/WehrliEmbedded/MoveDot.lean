/-
Dots move freely on the components of a surface.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalTheory
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PlaneWindow
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Moving dots

In a local theory of dotted surfaces the dots may be moved on each component of the surface, past
the other dots, by isotopies that keep the surface.  So only their number on each component counts.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_eq_of_dots_eq_insert`: a dot moves freely.
* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_eq_of_ncard_eq`: the number of dots counts.
-/

open Set Function Metric Topology Manifold Filter FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded.LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- The dots of a surface may be chosen at will. -/
theorem exists_dots (W : S) {P : Set (ℂ × ℝ)} (hP : P.Finite) (hPW : P ⊆ L.carrier W ∩ Ω) :
    ∃ W', L.carrier W' = L.carrier W ∧ L.dots W' = P :=
  L.exists_change W (L.isClosed W) (L.isSurfaceAt W) isCompact_empty (empty_subset _)
    (fun _ _ => Iff.rfl) hP hPW

/-- Near a point of a surface there are points of the surface off a finite set, and a dot moves
freely from one of them to another. -/
theorem exists_moveDot (W : S) {P : Set (ℂ × ℝ)} (hP : P.Finite) {z : ℂ × ℝ}
    (hz : z ∈ L.carrier W ∩ Ω) :
    (∃ᶠ u in 𝓝 z, u ∈ L.carrier W ∧ u ∉ P) ∧ ∀ᶠ U in (𝓝 z).smallSets, ∀ x ∈ U, ∀ y ∈ U,
      x ∉ P → y ∉ P → ∀ W₁ W₂, L.carrier W₁ = L.carrier W → L.carrier W₂ = L.carrier W →
        L.dots W₁ = insert x P → L.dots W₂ = insert y P → L.cls W₁ = L.cls W₂ := by
  obtain ⟨e, he, he0, hpl⟩ := exists_planeWindow (L.isSurfaceAt W z hz.1 hz.2) hz.1
    (L.isOpen.sdiff (hP.subset (t := P \ {z}) sdiff_subset).isClosed) ⟨hz.2, fun h => h.2 rfl⟩
  have hP0 : ∀ a : ℂ, e (a, 0) ∈ P → a = 0 := fun a ha => by
    by_contra h0
    refine (he.range_subset (mem_range_self (a, (0 : ℝ)))).2 ⟨ha, fun h1 => h0 ?_⟩
    exact congrArg Prod.fst (he.injective ((mem_singleton_iff.1 h1).trans he0.symm))
  have hc := he.contDiff.continuous
  refine ⟨?_, eventually_smallSets.2 ⟨range e, he.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, he0⟩,
    fun U hU x hx y hy hxP hyP W₁ W₂ h₁ h₂ d₁ d₂ => ?_⟩⟩
  · have h1 : Tendsto (fun a : ℂ => e (a, 0)) (𝓝[≠] 0) (𝓝 z) := by
      rw [← he0]
      exact ((hc.comp (by fun_prop : Continuous fun a : ℂ => (a, (0 : ℝ)))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact ⟨(hpl _).2 rfl, fun h => ha (hP0 a h)⟩
  · obtain ⟨⟨a, s⟩, rfl⟩ := hU hx
    obtain ⟨⟨b, t⟩, rfl⟩ := hU hy
    have hPW : P ⊆ L.carrier W := fun p hp =>
      h₁ ▸ (L.dots_subset W₁ (d₁ ▸ mem_insert_of_mem _ hp)).1
    obtain rfl : s = 0 := (hpl _).1 (h₁ ▸ (L.dots_subset W₁ (d₁ ▸ mem_insert _ _)).1)
    obtain rfl : t = 0 := (hpl _).1 (h₂ ▸ (L.dots_subset W₂ (d₂ ▸ mem_insert _ _)).1)
    -- the points of the plane that are no dots
    set B : Set ℂ := {a | e (a, 0) ∈ P}
    have hB : B.Finite := (finite_singleton 0).subset hP0
    obtain ⟨Φ, hΦ, hΦa⟩ := exists_isSupportedFamily_apply_eq hB.isClosed.isOpen_compl
      (hB.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
      (x := a) (y := b) hxP hyP
    obtain ⟨χ, hχ, -, hχ1, C, hC, -, hχ0⟩ := exists_contDiff_eq_one_near
      (isCompact_singleton (x := (0 : ℝ))) isOpen_univ (subset_univ _)
    have hχ1 : χ 0 = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 0 rfl).self_of_nhds
    obtain ⟨R, hR, hRe⟩ := (hΦ.fibre_fst hχ hC (subset_univ C) hχ0).exists_conj
      (hB.isClosed.isOpen_compl.prod isOpen_univ) he.contDiff.contDiffOn he.injective.injOn
      fun x _ => he.bijective_fderiv x
    have hRW : R 1 ⁻¹' L.carrier W = L.carrier W := by
      ext v
      by_cases hv : v ∈ e '' (Bᶜ ×ˢ univ)
      · obtain ⟨q, hq, rfl⟩ := hv
        rw [mem_preimage, hRe 1 q hq, hpl, hpl]
      · rw [mem_preimage, hR.eq_of_notMem 1 hv]
    refine L.cls_eq_of_isotopy (hR.mono ((image_subset_range _ _).trans
      (he.range_subset.trans sdiff_subset))) ?_ ?_
    · rw [h₁, h₂]
      conv_lhs => rw [← hRW]
      exact (hR.bijective 1).surjective.image_preimage _
    · rw [d₁, d₂, image_insert_eq, hRe 1 (a, 0) ⟨hxP, mem_univ _⟩]
      simp only [hχ1, one_mul, hΦa]
      congr 1
      refine (image_congr fun p hp => hR.eq_of_notMem 1 ?_).trans (image_id' _)
      rintro ⟨⟨c, s⟩, hc, rfl⟩
      obtain rfl : s = 0 := (hpl _).1 (hPW hp)
      exact hc.1 hp

/-- **A dot moves freely.**  Surfaces which differ in the place of one dot on a component have the
same class. -/
theorem cls_eq_of_dots_eq_insert {W W' : S} (h : L.carrier W = L.carrier W') {T : Set (ℂ × ℝ)}
    (hT : IsPreconnected T) (hTW : T ⊆ L.carrier W ∩ Ω) {x y : ℂ × ℝ} (hx : x ∈ T) (hy : y ∈ T)
    {P : Set (ℂ × ℝ)} (hxP : x ∉ P) (hyP : y ∉ P) (hW : L.dots W = insert x P)
    (hW' : L.dots W' = insert y P) : L.cls W = L.cls W' := by
  have hP : P.Finite := (L.finite_dots W).subset (hW ▸ subset_insert x P)
  have hPW : P ⊆ L.carrier W ∩ Ω := (subset_insert x P).trans (hW ▸ L.dots_subset W)
  -- the value `v` of the class with a dot at `u`
  let F : ℂ × ℝ → V → Prop := fun u v => u ∉ P → ∀ U, L.carrier U = L.carrier W →
    L.dots U = insert u P → L.cls U = v
  have hF : ∀ z ∈ T, ∃ᶠ u in 𝓝 z, ∃ U, u ∉ P ∧ L.carrier U = L.carrier W ∧
      L.dots U = insert u P := fun z hz => by
    refine ((L.exists_moveDot W hP (hTW hz)).1.and_eventually
      (L.isOpen.mem_nhds (hTW hz).2)).mono fun u hu => ?_
    obtain ⟨U, hU⟩ := L.exists_dots W (hP.insert u) (insert_subset ⟨hu.1.1, hu.2⟩ hPW)
    exact ⟨U, hu.1.2, hU⟩
  have key : ∀ a ∈ T, ∃ v, ∀ᶠ b in 𝓝 a, ∀ᶠ u in 𝓝 b, F u v := fun a ha => by
    obtain ⟨N, hN, hNa⟩ := eventually_smallSets.1 (L.exists_moveDot W hP (hTW ha)).2
    obtain ⟨u, ⟨U, hu, hU, hUu⟩, huN⟩ := ((hF a ha).and_eventually hN).exists
    refine ⟨L.cls U, eventually_eventually_nhds.2 ?_⟩
    filter_upwards [hN] with u' hu' hu'P U' hU' hUu'
    exact hNa N subset_rfl u' hu' u huN hu'P hu U' U hU' hU hUu' hUu
  obtain ⟨v, hv, hv'⟩ := hT.induction₂' (fun a b => ∃ v, (∀ᶠ u in 𝓝 a, F u v) ∧ ∀ᶠ u in 𝓝 b, F u v)
    (fun a ha => by
      obtain ⟨v, hv⟩ := key a ha
      filter_upwards [nhdsWithin_le_nhds hv] with b hb
      exact ⟨⟨v, hv.self_of_nhds, hb⟩, v, hb, hv.self_of_nhds⟩)
    (fun a b c _ hb _ ⟨v, hav, hbv⟩ ⟨v', hbv', hcv'⟩ => by
      obtain ⟨u, ⟨U, hu, hU, hUu⟩, h1, h2⟩ := ((hF b hb).and_eventually (hbv.and hbv')).exists
      rw [← h1 hu U hU hUu, h2 hu U hU hUu] at hav
      exact ⟨v', hav, hcv'⟩) hx hy
  rw [hv.self_of_nhds hxP W rfl hW, hv'.self_of_nhds hyP W' h.symm hW']

/-- **The number of dots counts.**  Surfaces with the same number of dots on a component, and the
same dots elsewhere, have the same class. -/
theorem cls_eq_of_ncard_eq {W W' : S} (h : L.carrier W = L.carrier W') {T : Set (ℂ × ℝ)}
    (hT : IsPreconnected T) (hTW : T ⊆ L.carrier W ∩ Ω) (hoff : L.dots W \ T = L.dots W' \ T)
    (hn : (L.dots W ∩ T).ncard = (L.dots W' ∩ T).ncard) : L.cls W = L.cls W' := by
  have hf' := L.finite_dots W'
  induction hm : (L.dots W \ L.dots W').ncard generalizing W with
  | zero =>
    have hf := L.finite_dots W
    have h1 : L.dots W ⊆ L.dots W' := by
      rwa [ncard_eq_zero hf.sdiff, sdiff_eq_empty] at hm
    have h2 := eq_of_subset_of_ncard_le (inter_subset_inter_left T h1) hn.ge (hf'.inter_of_left T)
    refine congrArg _ (L.ext h ?_)
    rw [← sdiff_union_inter (L.dots W) T, hoff, h2, sdiff_union_inter]
  | succ m ih =>
    have hf := L.finite_dots W
    obtain ⟨x, hx, hxW'⟩ := nonempty_of_ncard_ne_zero (hm.trans_ne m.succ_ne_zero)
    have hxT : x ∈ T := by
      by_contra h1
      exact hxW' (hoff.subset ⟨hx, h1⟩).1
    obtain ⟨y, hy, hyW⟩ : ∃ y ∈ L.dots W' ∩ T, y ∉ L.dots W ∩ T := by
      by_contra! h1
      have h2 := eq_of_subset_of_ncard_le h1 hn.le (hf.inter_of_left T)
      exact hxW' (h2.superset ⟨hx, hxT⟩).1
    have hyW : y ∉ L.dots W := fun h1 => hyW ⟨h1, hy.2⟩
    obtain ⟨W'', h₁, h₂⟩ := L.exists_dots W (P := insert y (L.dots W \ {x}))
      (hf.sdiff.insert y) (insert_subset (hTW hy.2) (sdiff_subset.trans (L.dots_subset W)))
    have h3 : L.cls W = L.cls W'' := L.cls_eq_of_dots_eq_insert h₁.symm hT hTW hxT hy.2
      (P := L.dots W \ {x}) (fun h1 => h1.2 rfl) (fun h1 => hyW h1.1) (by
        rw [insert_sdiff_singleton, insert_eq_of_mem hx]) h₂
    rw [h3]
    refine ih (h₁.trans h) (by rwa [h₁]) ?_ ?_ ?_
    · rw [h₂, insert_sdiff_of_mem _ hy.2, ← hoff]
      ext z
      simp only [Set.mem_sdiff, mem_singleton_iff]
      exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, fun h2 => h1.2 (h2 ▸ hxT)⟩, h1.2⟩⟩
    · have h4 : L.dots W'' ∩ T = insert y ((L.dots W ∩ T) \ {x}) := by
        rw [h₂, insert_inter_of_mem hy.2, sdiff_inter_right_comm]
      rw [h4, ← hn, ncard_insert_of_notMem (fun h1 => hyW h1.1.1) (hf.inter_of_left T).sdiff,
        ncard_sdiff_singleton_add_one (show x ∈ L.dots W ∩ T from ⟨hx, hxT⟩) (hf.inter_of_left T)]
    · have h4 : L.dots W'' \ L.dots W' = (L.dots W \ L.dots W') \ {x} := by
        rw [h₂, insert_sdiff_of_mem _ hy.1, Set.sdiff_sdiff_comm]
      rw [h4, ncard_sdiff_singleton_of_mem (show x ∈ L.dots W \ L.dots W' from ⟨hx, hxW'⟩), hm,
        Nat.add_sub_cancel]

end ComparisonTheorems.WehrliEmbedded.LocalTheory
