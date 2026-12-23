/-
Annuli about a continuum of the punctured plane that separates its two ends.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.PairSeparation
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Canon.StandardForms.NewtonPolygon.Proofs.EnclosingCurve

/-!
# Annuli about separating continua of the punctured plane

A compact set of the punctured plane whose complement has the two ends as its only components,
each of its relatively clopen pieces being adjacent to both, is connected, and in every
neighbourhood it lies in the closed annulus between two nested Jordan curves about the origin.
Such an annulus is recognised in other coordinates from the separation alone, and any two of
them are carried onto each other by isotopies with compact support in the punctured plane.

## Main results

* `Jordan.isPreconnected_of_two_sided`
* `Jordan.exists_annulus_about_separating`
* `Jordan.inside_sdiff_cell_of_separating`
* `Jordan.exists_isotopy_annulus`
-/

open Set Metric Topology

namespace Jordan

/-- A compact set whose inside is connected and all of whose relatively clopen pieces are adjacent
to the inside and to the outside is connected. -/
theorem isPreconnected_of_two_sided {K : Set ℂ} (hK : IsCompact K) {a : ℂ} (ha : a ∈ inside K)
    (hin : IsPreconnected (inside K))
    (hside : ∀ Q ⊆ K, IsClosed Q → IsClosed (K \ Q) → Q.Nonempty →
      (Q ∩ closure (inside K)).Nonempty ∧ (Q ∩ closure (outside K)).Nonempty) :
    IsPreconnected K := by
  obtain ⟨b, hb⟩ := outside_nonempty hK
  have key : ∀ Q Q', IsClosed Q → IsClosed Q' → Disjoint Q Q' → Q ∪ Q' = K → Q'.Nonempty →
      b ∈ connectedComponentIn Qᶜ a := by
    intro Q Q' hQ hQ' hd hu hne
    by_contra hb'
    set G := connectedComponentIn Qᶜ a
    have hQK : Kᶜ ⊆ Qᶜ := compl_subset_compl.2 (hu ▸ subset_union_left)
    have hGo : IsOpen G := hQ.isOpen_compl.connectedComponentIn
    have hinG : inside K ⊆ G :=
      hin.subset_connectedComponentIn ha (inside_subset_compl.trans hQK)
    have houtG : Disjoint (outside K) G := disjoint_left.2 fun x hx hxG => hb' (by
      show b ∈ connectedComponentIn Qᶜ a
      rw [connectedComponentIn_eq hxG]
      exact (isPreconnected_outside hK).subset_connectedComponentIn hx
        (outside_subset_compl.trans hQK) hb)
    have hQ1 : Q' ∩ G = Q' ∩ closure G := by
      refine subset_antisymm (inter_subset_inter_right _ subset_closure) fun x hx => ⟨hx.1, ?_⟩
      exact (closure_connectedComponentIn_compl_subset hQ a hx.2).resolve_right
        fun h => disjoint_left.1 hd h hx.1
    have hQ'K : Q' ⊆ K := hu ▸ subset_union_right
    have hdiff : K \ (Q' ∩ G) = Q ∪ (Q' \ G) := by
      ext x
      constructor
      · intro hx
        rcases hu.ge hx.1 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, fun hG => hx.2 ⟨h, hG⟩⟩
      · rintro (h | h)
        · exact ⟨hu ▸ Or.inl h, fun h' => disjoint_left.1 hd h h'.1⟩
        · exact ⟨hQ'K h.1, fun h' => h.2 h'.2⟩
    rcases (Q' ∩ G).eq_empty_or_nonempty with he | hne'
    · obtain ⟨⟨x, hxQ, hx⟩, -⟩ := hside Q' hQ'K hQ'
        (by rw [← hu, union_sdiff_cancel_right hd.le_bot]; exact hQ) hne
      have hxc : x ∈ closure G := closure_mono hinG hx
      exact eq_empty_iff_forall_notMem.1 he x (hQ1.ge ⟨hxQ, hxc⟩)
    · obtain ⟨-, x, hx, hx'⟩ := hside _ (inter_subset_left.trans hQ'K)
        (hQ1 ▸ hQ'.inter isClosed_closure)
        (by rw [hdiff]; exact hQ.union (hQ'.sdiff hGo)) hne'
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx' G hGo hx.2
      exact disjoint_left.1 houtG hy' hy
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hcov hne hne' => ?_
  by_contra h
  have hd : Disjoint (K ∩ t) (K ∩ t') :=
    disjoint_left.2 fun x hx hx' => h ⟨x, hx.1, hx.2, hx'.2⟩
  have hu : (K ∩ t) ∪ (K ∩ t') = K := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hcov]
  have h1 := key _ _ (hK.isClosed.inter ht) (hK.isClosed.inter ht') hd hu hne'
  have h2 := key _ _ (hK.isClosed.inter ht') (hK.isClosed.inter ht) hd.symm
    (by rw [union_comm, hu]) hne
  have h3 := mem_connectedComponentIn_union (hK.inter_right ht) (hK.inter_right ht')
    (by rw [hd.inter_eq]; exact isPreconnected_empty) h1 h2
  rw [hu] at h3
  exact disjoint_left.1 (disjoint_inside_outside K) (connectedComponentIn_subset_inside ha h3) hb

/-- **An annulus about a separating continuum.** If the connected compact set `K` has a connected
inside that contains the origin, then in every neighbourhood of `K` there is the closed region
between two nested Jordan curves about the origin, one inside `K`, the other about `K`. -/
theorem exists_annulus_about_separating {K U : Set ℂ} (hK : IsCompact K)
    (hKc : IsPreconnected K) (h0 : (0 : ℂ) ∈ inside K) (hin : IsPreconnected (inside K))
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ J₀ J₁ : Set ℂ, IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧ (0 : ℂ) ∈ inside J₀ ∧
      cell J₀ ⊆ inside K ∧ K ∪ inside K ⊆ inside J₁ ∧ cell J₁ \ inside J₀ ⊆ U := by
  have hKcl : IsClosed K := hK.isClosed
  have hIo : IsOpen (inside K) := isOpen_inside hKcl
  have hOo : IsOpen (outside K) := isOpen_outside hKcl
  have h0K : (0 : ℂ) ∉ K := h0.1
  have h0O : (0 : ℂ) ∉ outside K := fun h => disjoint_left.1 (disjoint_inside_outside K) h0 h
  have hclI : closure (inside K) ⊆ inside K ∪ K := fun x hx => by
    by_cases h : x ∈ inside K
    · exact Or.inl h
    · exact Or.inr (frontier_inside_subset hKcl (hIo.frontier_eq.ge ⟨hx, h⟩))
  -- the curve inside
  have hIc : IsPreconnected (inside K)ᶜ := by
    have he : (inside K)ᶜ = K ∪ closure (outside K) := by
      ext x
      constructor
      · intro hx
        by_cases hxK : x ∈ K
        · exact Or.inl hxK
        · exact Or.inr (subset_closure ((mem_inside_or_mem_outside hxK).resolve_left hx))
      · rintro (hx | hx) hxI
        · exact inside_subset_compl hxI hx
        · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ hIo hxI
          exact disjoint_left.1 (disjoint_inside_outside K) hy hy'
    obtain ⟨x, hx⟩ : (frontier (outside K)).Nonempty :=
      nonempty_frontier_iff.2 ⟨outside_nonempty hK, (ne_univ_iff_exists_notMem _).2 ⟨0, h0O⟩⟩
    rw [he]
    exact hKc.union x (frontier_outside_subset hK hx) (frontier_subset_closure hx)
      (isPreconnected_outside hK).closure
  have hL₀ : IsCompact (closure (inside K) \ U ∪ {(0 : ℂ)}) :=
    ((isBounded_inside hK).isCompact_closure.diff hU).union isCompact_singleton
  obtain ⟨L₀, hL₀c, hL₀p, hL₀s, hL₀I⟩ := exists_isCompact_isPreconnected_superset hIo hin hL₀
    (union_subset (fun x hx => (hclI hx.1).resolve_right fun h => hx.2 (hKU h))
      (singleton_subset_iff.2 h0))
  obtain ⟨J₀, hJ₀, hLJ₀, hJ₀I⟩ := StandardForms.NewtonPolygon.exists_isJordanCurve_enclosing hL₀c
    ⟨⟨0, hL₀s (Or.inr rfl)⟩, hL₀p⟩ hIo (isBounded_inside hK) hIc hL₀I
  have h0J₀ : (0 : ℂ) ∈ inside J₀ := hLJ₀ (hL₀s (Or.inr rfl))
  -- the curve about, found after an inversion
  set ι := PlaneCurve.inversion (0 : ℂ) with hι
  have hinv : Function.Involutive ι := PlaneCurve.inversion_involutive 0
  have hι0 : ι 0 = 0 := PlaneCurve.inversion_self 0
  have hιn : ∀ z, ‖ι z‖ = ‖z‖⁻¹ := fun z => by
    simpa using PlaneCurve.norm_inversion_sub 0 z
  set Ω := insert 0 (ι '' outside K) with hΩ
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hΩo : IsOpen Ω := by
    have : Ω = ι '' outside K ∪ ball 0 R⁻¹ := by
      refine subset_antisymm (insert_subset (Or.inr (mem_ball_self (inv_pos.2 hR0)))
        subset_union_left) (union_subset (subset_insert _ _) fun w hw => ?_)
      by_cases hw0 : w = 0
      · exact hw0 ▸ mem_insert _ _
      refine mem_insert_of_mem _ ⟨ι w, compl_closedBall_subset_outside hR ?_, hinv w⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, hιn, not_le,
        lt_inv_comm₀ hR0 (norm_pos_iff.2 hw0)]
      exact mem_ball_zero_iff.1 hw
    rw [this]
    exact (PlaneCurve.isOpen_image_inversion hOo h0O).union isOpen_ball
  have hΩb : Bornology.IsBounded Ω := by
    obtain ⟨ρ, hρ, hρI⟩ := Metric.isOpen_iff.1 hIo 0 h0
    refine isBounded_closedBall.subset (insert_subset (mem_closedBall_self (inv_nonneg.2 hρ.le))
      (image_subset_iff.2 fun z hz => mem_closedBall_zero_iff.2 ?_))
    rw [hιn]
    refine inv_anti₀ hρ (not_lt.1 fun h => ?_)
    exact disjoint_left.1 (disjoint_inside_outside K) (hρI (mem_ball_zero_iff.2 h)) hz
  have hT0 : (0 : ℂ) ∉ K ∪ (inside K \ {0}) := by
    rintro (h | h)
    exacts [h0K h, h.2 rfl]
  have hΩc : Ωᶜ = ι '' (K ∪ (inside K \ {0})) := by
    ext x
    constructor
    · intro hx
      refine ⟨ι x, ?_, hinv x⟩
      have hx0 : ι x ≠ 0 := fun h => hx (by
        rw [← hinv x, h, hι0]
        exact mem_insert _ _)
      by_cases hxK : ι x ∈ K
      · exact Or.inl hxK
      · rcases mem_inside_or_mem_outside hxK with h | h
        · exact Or.inr ⟨h, hx0⟩
        · exact absurd (show x ∈ Ω from mem_insert_of_mem _ ⟨ι x, h, hinv x⟩) hx
    · rintro ⟨y, hy, rfl⟩ (h | ⟨z, hz, hzy⟩)
      · exact hT0 (by rwa [← hinv y, h, hι0] at hy)
      · rw [hinv.injective hzy] at hz
        rcases hy with hy | hy
        · exact outside_subset_compl hz hy
        · exact disjoint_left.1 (disjoint_inside_outside K) hy.1 hz
  have hΩcc : IsPreconnected Ωᶜ := by
    rw [hΩc]
    refine IsPreconnected.image ?_ _
      ((PlaneCurve.continuousOn_inversion 0).mono (subset_compl_singleton_iff.2 hT0))
    obtain ⟨x, hx⟩ : (frontier (inside K)).Nonempty :=
      nonempty_frontier_iff.2 ⟨⟨0, h0⟩, (ne_univ_iff_exists_notMem _).2
        ⟨(outside_nonempty hK).some, fun h => disjoint_left.1 (disjoint_inside_outside K) h
          (outside_nonempty hK).some_mem⟩⟩
    have hxK : x ∈ K := frontier_inside_subset hKcl hx
    have hx' : x ∈ closure (inside K \ {0}) := by
      refine mem_closure_iff.2 fun o ho hxo => ?_
      obtain ⟨y, ⟨hy, hy0⟩, hyI⟩ := mem_closure_iff.1 (frontier_subset_closure hx)
        (o ∩ {0}ᶜ) (ho.inter isOpen_compl_singleton) ⟨hxo, fun h => h0K (by rwa [← h])⟩
      exact ⟨y, hy, hyI, hy0⟩
    have he : K ∪ (inside K \ {0}) = K ∪ (inside K \ {0} ∪ {x}) := by
      rw [← union_assoc]
      exact (union_eq_left.2 (singleton_subset_iff.2 (show x ∈ K ∪ inside K \ {0} from
        Or.inl hxK))).symm
    rw [he]
    exact hKc.union x hxK (Or.inr rfl)
      ((SurfaceHomogeneous.isPreconnected_diff_singleton hIo hin 0).subset_closure
        subset_union_left (union_subset subset_closure (singleton_subset_iff.2 hx')))
  have hclΩ : closure Ω ⊆ Ω ∪ ι '' K := fun x hx => by
    by_contra h
    obtain ⟨hxΩ, hxK⟩ := not_or.1 h
    obtain ⟨y, hy | hy, rfl⟩ := hΩc.le hxΩ
    · exact hxK (mem_image_of_mem ι hy)
    obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.1 hx (ι '' (inside K \ {0}))
      (PlaneCurve.isOpen_image_inversion (hIo.sdiff isClosed_singleton) fun h => h.2 rfl)
      (mem_image_of_mem ι hy)
    exact (hΩc.ge (image_mono subset_union_right hz)) hzΩ
  have hU0 : IsOpen (ι '' (U \ {0})) :=
    PlaneCurve.isOpen_image_inversion (hU.sdiff isClosed_singleton) fun h => h.2 rfl
  have hL₁ : IsCompact (closure Ω \ ι '' (U \ {0})) := hΩb.isCompact_closure.diff hU0
  have hL₁Ω : closure Ω \ ι '' (U \ {0}) ⊆ Ω := fun x hx =>
    (hclΩ hx.1).resolve_right fun ⟨y, hy, he⟩ =>
      hx.2 ⟨y, ⟨hKU hy, fun h => h0K (h ▸ hy)⟩, he⟩
  have hΩp : IsPreconnected Ω := by
    have hI' : IsPreconnected (ι '' outside K) := (isPreconnected_outside hK).image _
      ((PlaneCurve.continuousOn_inversion 0).mono (subset_compl_singleton_iff.2 h0O))
    refine hI'.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine mem_closure_iff.2 fun o ho h0o => ?_
    obtain ⟨ρ, hρ, hρo⟩ := Metric.isOpen_iff.1 (ho.inter hΩo) 0 ⟨h0o, mem_insert _ _⟩
    have hw := hρo (show (↑(ρ / 2) : ℂ) ∈ ball (0 : ℂ) ρ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    exact ⟨_, hw.1, hw.2.resolve_left (Complex.ofReal_ne_zero.2 (by linarith))⟩
  obtain ⟨L₁, hL₁c, hL₁p, hL₁s, hL₁Ω'⟩ :=
    exists_isCompact_isPreconnected_superset hΩo hΩp hL₁ hL₁Ω
  have h0L : (0 : ℂ) ∈ L₁ := hL₁s ⟨subset_closure (mem_insert _ _), fun ⟨y, hy, he⟩ =>
    hy.2 (show y = 0 by rw [← hinv y, he, hι0])⟩
  obtain ⟨J₁', hJ₁', hLJ₁, hJ₁Ω⟩ := StandardForms.NewtonPolygon.exists_isJordanCurve_enclosing
    hL₁c ⟨⟨0, h0L⟩, hL₁p⟩ hΩo hΩb hΩcc hL₁Ω'
  have h0J₁ : (0 : ℂ) ∈ inside J₁' := hLJ₁ h0L
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ₁'
  have hJ₁ : IsJordanCurve (ι '' range γ) :=
    ⟨ι ∘ γ, (PlaneCurve.continuousOn_inversion 0).comp_continuous hγ fun ζ h =>
      h0J₁.1 ⟨ζ, h⟩, hinv.injective.comp hγi, range_comp ι γ⟩
  have hinJ : inside (ι '' range γ) = insert 0 (ι '' outside (range γ)) :=
    PlaneCurve.inside_inversion hγ hγi h0J₁
  have houtT : ∀ y ∈ K ∪ (inside K \ {0}), y ∈ inside (ι '' range γ) := fun y hy => by
    rw [hinJ]
    have hyc : ι y ∉ cell (range γ) := fun h => hΩc.ge (mem_image_of_mem ι hy) (hJ₁Ω h)
    exact mem_insert_of_mem _ ⟨ι y,
      (mem_inside_or_mem_outside fun h => hyc (Or.inr h)).resolve_left fun h => hyc (Or.inl h),
      hinv y⟩
  refine ⟨J₀, ι '' range γ, hJ₀, hJ₁, h0J₀, hJ₀I, fun y hy => ?_, fun x ⟨hx, hx0⟩ => ?_⟩
  · by_cases hy0 : y = 0
    · rw [hinJ, hy0]
      exact mem_insert _ _
    · exact houtT y (hy.imp id fun h => ⟨h, hy0⟩)
  · by_contra hxU
    have hxK : x ∉ K := fun h => hxU (hKU h)
    rcases mem_inside_or_mem_outside hxK with h | h
    · exact hx0 (hLJ₀ (hL₀s (Or.inl ⟨subset_closure h, hxU⟩)))
    have hxi : ι x ∈ inside (range γ) := hLJ₁ (hL₁s
      ⟨subset_closure (mem_insert_of_mem _ (mem_image_of_mem ι h)),
        fun ⟨z, hz, he⟩ => hxU (hinv.injective he ▸ hz.1)⟩)
    rcases hx with hx | ⟨z, hz, he⟩
    · rw [hinJ] at hx
      rcases hx with hx | ⟨z, hz, he⟩
      · exact h0O (hx ▸ h)
      · rw [← he, hinv] at hxi
        exact disjoint_left.1 (disjoint_inside_outside _) hxi hz
    · rw [← he, hinv] at hxi
      exact disjoint_left.1 (disjoint_inside _) hxi hz

/-- The region between a Jordan curve and one inside it is connected. -/
theorem isPreconnected_inside_sdiff_cell {J₀ J₁ : Set ℂ} (hJ₀ : IsJordanCurve J₀)
    (hJ₁ : IsJordanCurve J₁) (h01 : J₀ ⊆ inside J₁) : IsPreconnected (inside J₁ \ cell J₀) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have ho : ∀ {x}, x ∈ inside J₁ \ cell J₀ → x ∈ outside J₀ := fun {x} hx =>
    (mem_inside_or_mem_outside fun h => hx.2 (Or.inr h)).resolve_left fun h => hx.2 (Or.inl h)
  have h := mem_connectedComponentIn_union hJ₀.isCompact hJ₁.isCompact
    (by rw [((disjoint_inside J₁).mono_left h01).inter_eq]; exact isPreconnected_empty)
        ((hJ₀.isConnected_outside.isPreconnected).subset_connectedComponentIn (ho ha)
      outside_subset_compl (ho hb))
    (hJ₁.isConnected_inside.isPreconnected.subset_connectedComponentIn ha.1
      inside_subset_compl hb.1)
  refine ⟨connectedComponentIn (J₀ ∪ J₁)ᶜ a, fun x hx => ?_,
      mem_connectedComponentIn fun h' => h'.elim (fun h' => ha.2 (Or.inr h'))
        (inside_subset_compl ha.1), h, isPreconnected_connectedComponentIn⟩
  have h1 : x ∈ inside J₁ := connectedComponentIn_subset_inside ha.1
    (connectedComponentIn_mono a (compl_subset_compl.2 subset_union_right) hx)
  have h2 : x ∈ outside J₀ := connectedComponentIn_subset_outside (ho ha)
    (connectedComponentIn_mono a (compl_subset_compl.2 subset_union_left) hx)
  exact ⟨h1, fun h' => h'.elim (disjoint_left.1 (disjoint_inside_outside _) · h2)
    (outside_subset_compl h2)⟩

/-- **Recognition of an annulus.** Let the bounded domain `W` with frontier in the disjoint
Jordan curves `A` and `B`, both adjacent to it, contain the compact set `K`, whose inside
contains `B` and the origin and whose outside contains `A`.  If the origin is off the closure of
`W`, then `B` is inside `A`, the origin inside `B`, and `W` is the region between them. -/
theorem inside_sdiff_cell_of_separating {A B W K : Set ℂ} (hA : IsJordanCurve A)
    (hB : IsJordanCurve B) (hd : Disjoint A B) (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hWb : Bornology.IsBounded W) (hWd : Disjoint W (A ∪ B)) (hWf : frontier W ⊆ A ∪ B)
    (hAW : A ⊆ closure W) (hBW : B ⊆ closure W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hKne : K.Nonempty) (h0 : (0 : ℂ) ∈ inside K) (hBK : B ⊆ inside K) (hAK : A ⊆ outside K)
    (h0W : (0 : ℂ) ∉ closure W) :
    B ⊆ inside A ∧ (0 : ℂ) ∈ inside B ∧ W = inside A \ cell B := by
  obtain ⟨w, hw⟩ := hKne
  have hwW : w ∈ W := hKW hw
  have hWA : Disjoint W A := hWd.mono_right subset_union_left
  have hWB : Disjoint W B := hWd.mono_right subset_union_right
  have hmeet : ∀ C, IsPreconnected C → Disjoint C (A ∪ B) → (C ∩ W).Nonempty → C ⊆ W := by
    intro C hC hCd hCW
    refine hC.subset_left_of_subset_union hWo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) hCW
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr fun h => disjoint_left.1 hCd hx (hWf (hWo.frontier_eq.ge ⟨h, hxW⟩))
  -- the outer curve is outside the inner one, hence so is the domain
  have hOB : outside K ⊆ outside B := fun x hx => by
    refine (mem_inside_or_mem_outside fun h => ?_).resolve_left fun h => ?_
    · exact disjoint_left.1 (disjoint_inside_outside K) (hBK h) hx
    · refine not_isBounded_outside hK ((isBounded_inside hB.isCompact).subset ?_)
      exact ((isPreconnected_outside hK).subset_connectedComponentIn hx fun y hy hyB =>
        disjoint_left.1 (disjoint_inside_outside K) (hBK hyB) hy).trans
        (connectedComponentIn_subset_inside h)
  have hWoB : W ⊆ outside B := fun x hx => by
    refine (mem_inside_or_mem_outside fun h => disjoint_left.1 hWB hx h).resolve_left fun h => ?_
    have hWin : W ⊆ inside B := (hWc.subset_connectedComponentIn hx
      fun y hy hyB => disjoint_left.1 hWB hy hyB).trans (connectedComponentIn_subset_inside h)
    obtain ⟨a, ha⟩ := hA.nonempty
    have hac : a ∈ cell B := by
      rw [hB.cell_eq_closure]
      exact closure_mono hWin (hAW ha)
    exact hac.elim (disjoint_left.1 (disjoint_inside_outside B) · (hOB (hAK ha)))
      (disjoint_left.1 hd ha)
  -- the domain is inside the outer curve
  have hwA : w ∈ inside A := by
    refine (mem_inside_or_mem_outside fun h => disjoint_left.1 hWA hwW h).resolve_right fun h => ?_
    obtain ⟨r, hr⟩ := ((hA.isCompact.isBounded.union hB.isCompact.isBounded).union hWb
      ).subset_closedBall (0 : ℂ)
    obtain ⟨b, hb⟩ := nonempty_compl_closedBall (0 : ℂ) r
    have hbA : b ∈ outside A := compl_closedBall_subset_outside
      ((subset_union_left.trans subset_union_left).trans hr) hb
    have hbB : b ∈ outside B := compl_closedBall_subset_outside
      ((subset_union_right.trans subset_union_left).trans hr) hb
    have hbc := mem_connectedComponentIn_union hA.isCompact hB.isCompact
      (by rw [hd.inter_eq]; exact isPreconnected_empty)
      (hA.isConnected_outside.isPreconnected.subset_connectedComponentIn h
        outside_subset_compl hbA)
      (hB.isConnected_outside.isPreconnected.subset_connectedComponentIn (hWoB hwW)
        outside_subset_compl hbB)
    exact hb (hr (Or.inr (hmeet _ isPreconnected_connectedComponentIn
      (disjoint_left.2 fun x hx => connectedComponentIn_subset (A ∪ B)ᶜ w hx)
      ⟨w, mem_connectedComponentIn (show w ∈ (A ∪ B)ᶜ from disjoint_left.1 hWd hwW), hwW⟩ hbc)))
  have hWiA : W ⊆ inside A := (hWc.subset_connectedComponentIn hwW
    fun y hy hyA => disjoint_left.1 hWA hy hyA).trans (connectedComponentIn_subset_inside hwA)
  have hBA : B ⊆ inside A := fun b hb => by
    have h : b ∈ cell A := by
      rw [hA.cell_eq_closure]
      exact closure_mono hWiA (hBW hb)
    exact h.resolve_right fun h => disjoint_left.1 hd h hb
  have heq : W = inside A \ cell B := by
    refine subset_antisymm (fun x hx => ⟨hWiA hx, fun h => h.elim
      (disjoint_left.1 (disjoint_inside_outside B) · (hWoB hx)) (disjoint_left.1 hWB hx)⟩) ?_
    refine hmeet _ (isPreconnected_inside_sdiff_cell hB hA hBA) (disjoint_left.2 ?_)
      ⟨w, ⟨hwA, fun h => h.elim (disjoint_left.1 (disjoint_inside_outside B) · (hWoB hwW))
        (disjoint_left.1 hWB hwW)⟩, hwW⟩
    rintro x hx (h | h)
    exacts [inside_subset_compl hx.1 h, hx.2 (Or.inr h)]
  -- the origin
  have h0A : (0 : ℂ) ∈ inside A := by
    refine (mem_inside_or_mem_outside fun h => disjoint_left.1 (disjoint_inside_outside K) h0
      (hAK h)).resolve_right fun h => ?_
    refine not_isBounded_outside hA.isCompact ((isBounded_inside hK).subset ?_)
    exact (hA.isConnected_outside.isPreconnected.subset_connectedComponentIn h fun y hy hyK =>
      disjoint_left.1 (disjoint_inside_outside A) (hWiA (hKW hyK)) hy).trans
      (connectedComponentIn_subset_inside h0)
  refine ⟨hBA, by_contra fun h => h0W (subset_closure ?_), heq⟩
  rw [heq]
  exact ⟨h0A, fun h' => h'.elim h fun hB0 => h0W (hBW hB0)⟩

/-- Two nested Jordan curves about the origin are made round, with any small enough radii, by an
isotopy that rests near the origin and far out. -/
theorem exists_isotopy_to_spheres {J₀ J₁ : Set ℂ} (hJ₀ : IsJordanCurve J₀)
    (hJ₁ : IsJordanCurve J₁) (h0 : (0 : ℂ) ∈ inside J₀) (h01 : J₀ ⊆ inside J₁) {a₁ : ℝ}
    (ha₁ : 0 < a₁) (hball : closedBall (0 : ℂ) a₁ ⊆ inside J₁) :
    ∃ a > 0, ∀ a₂, 0 < a₂ → a₂ ≤ a →
      ∃ L : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => L p.1 p.2) ∧
        L 0 = Homeomorph.refl ℂ ∧ L 1 '' J₁ = sphere 0 (17 * a₁ / 18) ∧
        L 1 '' J₀ = sphere 0 (17 * a₂ / 18) ∧
        ∃ δ > 0, ∃ R, ∀ t z, (‖z‖ < δ ∨ R ≤ ‖z‖) → L t z = z := by
  obtain ⟨b₁, hb₁⟩ := hJ₁.isCompact.isBounded.subset_ball 0
  obtain ⟨K₁, hK₁, hK₁0, hK₁1, hK₁in, hK₁out⟩ :=
    Surface.exists_isotopy_sphere_of_isJordanCurve hJ₁ ha₁ hball hb₁
  have hr : 0 < 17 * a₁ / 18 := by positivity
  have hJ : IsJordanCurve (K₁ 1 '' J₀) := hJ₀.image (K₁ 1)
  have hsub : K₁ 1 '' J₀ ⊆ ball 0 (17 * a₁ / 18) := by
    have h : K₁ 1 '' J₀ ⊆ K₁ 1 '' inside J₁ := image_mono h01
    rwa [← inside_image, hK₁1, inside_sphere hr] at h
  obtain ⟨b₂, -, hb₂, hJb⟩ := exists_lt_subset_ball hJ.isCompact hr hsub
  have h0' : (0 : ℂ) ∈ inside (K₁ 1 '' J₀) := by
    rw [inside_image]
    exact ⟨0, h0, hK₁in 1 0 (by rw [norm_zero]; exact half_pos ha₁)⟩
  obtain ⟨a, ha, haJ⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside 0 h0'
  refine ⟨a / 2, half_pos ha, fun a₂ ha₂ hle => ?_⟩
  obtain ⟨K₂, hK₂, hK₂0, hK₂1, hK₂in, hK₂out⟩ := Surface.exists_isotopy_sphere_of_isJordanCurve hJ
    ha₂ ((closedBall_subset_ball (by linarith)).trans haJ) hJb
  refine ⟨fun t => (K₁ t).trans (K₂ t),
    hK₂.comp (continuous_fst.prodMk hK₁), ?_, ?_, ?_,
    min (a₁ / 2) (a₂ / 2), lt_min (half_pos ha₁) (half_pos ha₂), max b₁ b₂, fun t z hz => ?_⟩
  · ext z
    simp [hK₁0, hK₂0]
  · show (fun z => K₂ 1 (K₁ 1 z)) '' J₁ = _
    rw [← image_image (K₂ 1) (K₁ 1), hK₁1]
    refine (image_congr fun z hz => hK₂out 1 z ?_).trans (image_id _)
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact hb₂.le
  · show (fun z => K₂ 1 (K₁ 1 z)) '' J₀ = _
    rw [← image_image (K₂ 1) (K₁ 1), hK₂1]
  · show K₂ t (K₁ t z) = z
    rcases hz with hz | hz
    · rw [hK₁in t z (hz.trans_le (min_le_left _ _)), hK₂in t z (hz.trans_le (min_le_right _ _))]
    · rw [hK₁out t z ((le_max_left _ _).trans hz), hK₂out t z ((le_max_right _ _).trans hz)]

/-- **Isotopy of annuli.** Any two closed regions between nested Jordan curves about the origin
correspond under an isotopy of the plane with compact support in the punctured plane, outer curve
to outer curve. -/
theorem exists_isotopy_annulus {P₀ P₁ Q₀ Q₁ : Set ℂ} (hP₀ : IsJordanCurve P₀)
    (hP₁ : IsJordanCurve P₁) (hP : (0 : ℂ) ∈ inside P₀) (hP01 : P₀ ⊆ inside P₁)
    (hQ₀ : IsJordanCurve Q₀) (hQ₁ : IsJordanCurve Q₁) (hQ : (0 : ℂ) ∈ inside Q₀)
    (hQ01 : Q₀ ⊆ inside Q₁) :
    ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
      K 0 = Homeomorph.refl ℂ ∧ K 1 '' P₁ = Q₁ ∧ K 1 '' P₀ = Q₀ ∧
      K 1 '' (cell P₁ \ inside P₀) = cell Q₁ \ inside Q₀ ∧
      ∃ A : Set ℂ, IsCompact A ∧ A ⊆ {0}ᶜ ∧ ∀ t z, z ∉ A → K t z = z := by
  have hmem : ∀ {J₀ J₁ : Set ℂ}, IsJordanCurve J₀ → IsJordanCurve J₁ → (0 : ℂ) ∈ inside J₀ →
      J₀ ⊆ inside J₁ → (0 : ℂ) ∈ inside J₁ := fun hJ₀ hJ₁ h h01 =>
    (hJ₁.subset_inside_of_isOpen hJ₀.isOpen_inside
      ((inside_subset_cell _).trans (hJ₁.cell_subset_of_subset_inside hJ₀ h01))) h
  obtain ⟨p, hp, hpP⟩ := Metric.isOpen_iff.1 hP₁.isOpen_inside 0 (hmem hP₀ hP₁ hP hP01)
  obtain ⟨q, hq, hqQ⟩ := Metric.isOpen_iff.1 hQ₁.isOpen_inside 0 (hmem hQ₀ hQ₁ hQ hQ01)
  have ha : 0 < min p q / 2 := half_pos (lt_min hp hq)
  obtain ⟨c, hc, hcP⟩ := exists_isotopy_to_spheres hP₀ hP₁ hP hP01 ha
    ((closedBall_subset_ball (by linarith [min_le_left p q])).trans hpP)
  obtain ⟨e, he, heQ⟩ := exists_isotopy_to_spheres hQ₀ hQ₁ hQ hQ01 ha
    ((closedBall_subset_ball (by linarith [min_le_right p q])).trans hqQ)
  obtain ⟨L, hL, hL0, hL1, hL1', δ, hδ, R, hLfix⟩ := hcP _ (lt_min hc he) (min_le_left c e)
  obtain ⟨N, hN, hN0, hN1, hN1', δ', hδ', R', hNfix⟩ := heQ _ (lt_min hc he) (min_le_right c e)
  let K : unitInterval → ℂ ≃ₜ ℂ := fun t =>
    ((L t).trans (N (unitInterval.symm t))).trans (N 1).symm
  have himg : ∀ {S T U}, L 1 '' S = T → N 1 '' U = T → K 1 '' S = U := fun {S T U} h h' => by
    show (fun z => (N 1).symm (N (unitInterval.symm 1) (L 1 z))) '' S = U
    rw [unitInterval.symm_one, hN0, ← image_image (N 1).symm, ← image_image (Homeomorph.refl ℂ)]
    simp [h, ← h', image_image]
  refine ⟨K, ?_, ?_, himg hL1 hN1, himg hL1' hN1', ?_, closedBall 0 (max R R') \ ball 0 (min δ δ'),
    (isCompact_closedBall _ _).diff isOpen_ball, fun z hz hz0 => hz.2 ?_, fun t z hz => ?_⟩
  · exact (N 1).symm.continuous.comp
      (hN.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk hL))
  · ext z
    simp [K, hL0, unitInterval.symm_zero]
  · rw [image_sdiff (K 1).injective, ← cell_image, ← inside_image, himg hL1 hN1, himg hL1' hN1']
  · rw [show z = 0 from hz0]
    exact mem_ball_self (lt_min hδ hδ')
  · have hz' : ‖z‖ < min δ δ' ∨ max R R' ≤ ‖z‖ := by
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      exact hz ⟨mem_closedBall_zero_iff.2 (not_le.1 h2).le,
        fun h' => h1 (mem_ball_zero_iff.1 h')⟩
    have hzL : L t z = z :=
      hLfix t z (hz'.imp (·.trans_le (min_le_left _ _)) ((le_max_left _ _).trans ·))
    have hzN : ∀ s, N s z = z := fun s =>
      hNfix s z (hz'.imp (·.trans_le (min_le_right _ _)) ((le_max_right _ _).trans ·))
    show (N 1).symm (N (unitInterval.symm t) (L t z)) = z
    rw [hzL, hzN, Homeomorph.symm_apply_eq, hzN]

end Jordan
