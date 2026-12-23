/-
Cutting Jordan cells by arcs between points of the net.
-/
import Canon.Lemmas.Jordan.Subdivision

/-!
# Crosscuts of cells

An open set `U` of the plane is cut into cells by a set `G` if every point of `U` off `G` lies
inside a Jordan curve which is contained in `G` and whose inside lies in `U` off `G`.  Such a
decomposition stays one when an arc with its ends in `G` and finitely many points in `G` is added
(`DefectTQFT.Net.CutIntoCells.union_image_Icc`): the arc is a chain of crosscuts, and a crosscut
divides a cell into two by the theta-curve theorem.  So the components of `U` off a connected
arrangement of arcs are discs.
-/

open Set Metric Topology

namespace DefectTQFT.Net

noncomputable section

/-- Every point of `U` off `G` lies inside a Jordan curve in `G` whose inside is in `U` off `G`. -/
def CutIntoCells (U G : Set ℂ) : Prop :=
  ∀ z ∈ U \ G, ∃ J, Jordan.IsJordanCurve J ∧ J ⊆ G ∧ z ∈ Jordan.inside J ∧
    Jordan.inside J ⊆ U \ G

variable {U G : Set ℂ}

/-- A cell is the component of its points off `G`. -/
theorem CutIntoCells.connectedComponentIn_eq {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hJG : J ⊆ G) (hsub : Jordan.inside J ⊆ U \ G) {z : ℂ} (hz : z ∈ Jordan.inside J) :
    connectedComponentIn (U \ G) z = Jordan.inside J :=
  Subset.antisymm
    (Jordan.subset_inside_of_isPreconnected isPreconnected_connectedComponentIn
      (disjoint_left.2 fun _ hx hxJ => (connectedComponentIn_subset _ _ hx).2 (hJG hxJ))
      (mem_connectedComponentIn (hsub hz)) hz)
    (hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn hz hsub)

/-- **One crosscut.** An arc with its ends in `G` and the rest in `U` off `G` cuts cells into
cells. -/
theorem CutIntoCells.union_arc (h : CutIntoCells U G) {L : Set ℂ} {p q : ℂ}
    (hL : Jordan.IsArc L p q) (hp : p ∈ G) (hq : q ∈ G) (hLU : L \ {p, q} ⊆ U \ G) :
    CutIntoCells U (G ∪ L) := by
  intro z hz
  obtain ⟨J, hJ, hJG, hzJ, hJU⟩ := h z ⟨hz.1, fun hzG => hz.2 (Or.inl hzG)⟩
  by_cases hmeet : Disjoint (Jordan.inside J) L
  · exact ⟨J, hJ, hJG.trans subset_union_left, hzJ, fun x hx => ⟨(hJU hx).1,
      fun hxGL => hxGL.elim (hJU hx).2 fun hxL => disjoint_left.1 hmeet hx hxL⟩⟩
  -- the arc runs inside this cell between two points of its curve
  obtain ⟨γ, hγ, hγinj, hγL, hγ0, hγ1⟩ := hL
  have hmid : γ '' Ioo 0 1 = L \ {p, q} := by
    rw [← Icc_sdiff_both, (hγinj.mono Subset.rfl).image_sdiff_subset
      (insert_subset_iff.2 ⟨left_mem_Icc.2 zero_le_one, singleton_subset_iff.2
        (right_mem_Icc.2 zero_le_one)⟩), hγL, image_pair, hγ0, hγ1]
  replace hL : Jordan.IsArc L p q := ⟨γ, hγ, hγinj, hγL, hγ0, hγ1⟩
  have hpre : IsPreconnected (L \ {p, q}) :=
    hmid ▸ isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self)
  have hclos : L ⊆ closure (L \ {p, q}) := by
    rw [← hmid, ← hγL, ← closure_Ioo (zero_ne_one' ℝ)]
    exact ContinuousOn.image_closure (by rwa [closure_Ioo (zero_ne_one' ℝ)])
  have hLin : L \ {p, q} ⊆ Jordan.inside J := by
    obtain ⟨y, hyJ, hyL⟩ := not_disjoint_iff.1 hmeet
    have hy : y ∈ L \ {p, q} := ⟨hyL, by
      rintro (rfl | rfl)
      exacts [(hJU hyJ).2 hp, (hJU hyJ).2 hq]⟩
    rw [← CutIntoCells.connectedComponentIn_eq hJ hJG hJU hyJ]
    exact hpre.subset_connectedComponentIn hy hLU
  have hend : ∀ x ∈ ({p, q} : Set ℂ), x ∈ J := by
    intro x hx
    have hxG : x ∈ G := by rcases hx with rfl | rfl <;> assumption
    have hxcl : x ∈ Jordan.cell J := by
      rw [hJ.cell_eq_closure]
      exact closure_mono hLin (hclos
        (by rcases hx with rfl | rfl; exacts [hL.left_mem, hL.right_mem]))
    exact hxcl.resolve_left fun hi => (hJU hi).2 hxG
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ :=
    hJ.exists_arcs (hend p (Or.inl rfl)) (hend q (Or.inr rfl)) hL.ne
  obtain ⟨hc₁, hc₂, -, heq⟩ := Jordan.inside_eq_union_of_crosscut hJ h₁ h₂ hun hint hL fun x hx => by
    by_cases hxe : x ∈ ({p, q} : Set ℂ)
    exacts [Or.inr hxe, Or.inl (hLin ⟨hx, hxe⟩)]
  have hside : ∀ J', J' ⊆ J → Jordan.inside (J' ∪ L) ⊆ Jordan.inside J →
      J' ∪ L ⊆ G ∪ L ∧ Jordan.inside (J' ∪ L) ⊆ U \ (G ∪ L) := fun J' hJ' hsub =>
    ⟨union_subset_union_left _ (hJ'.trans hJG), fun x hx => ⟨(hJU (hsub hx)).1,
      fun hxGL => hxGL.elim (hJU (hsub hx)).2
        fun hxL => Jordan.inside_subset_compl hx (Or.inr hxL)⟩⟩
  have hz' := heq ▸ hzJ
  rcases hz' with (hz₁ | hz₂) | hzL
  · obtain ⟨ha, hb⟩ := hside J₁ (hun ▸ subset_union_left)
      fun x hx => heq ▸ Or.inl (Or.inl hx)
    exact ⟨_, hc₁, ha, hz₁, hb⟩
  · obtain ⟨ha, hb⟩ := hside J₂ (hun ▸ subset_union_right)
      fun x hx => heq ▸ Or.inl (Or.inr hx)
    exact ⟨_, hc₂, ha, hz₂, hb⟩
  · exact absurd (Or.inr hzL.1) hz.2

/-- **A chain of crosscuts.** A curve, injective on its interval, with ends in `G`, the rest in
`U`, and finitely many parameters in `G`, cuts cells into cells. -/
theorem CutIntoCells.union_image_Icc (h : CutIntoCells U G) {α : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn α (Icc a b)) (hinj : InjOn α (Icc a b)) (ha : α a ∈ G) (hb : α b ∈ G)
    (hU : MapsTo α (Ioo a b) U) (hfin : (Ioo a b ∩ α ⁻¹' G).Finite) :
    CutIntoCells U (G ∪ α '' Icc a b) := by
  induction hn : hfin.toFinset.card using Nat.strong_induction_on generalizing a b G with
  | _ n ih =>
    by_cases hne : (Ioo a b ∩ α ⁻¹' G).Nonempty
    swap
    · refine h.union_arc (Jordan.IsArc.of_Icc hab hc hinj) ha hb ?_
      rintro _ ⟨⟨t, ht, rfl⟩, hte⟩
      have hto : t ∈ Ioo a b := ⟨ht.1.lt_of_ne fun e => hte (Or.inl (by rw [e])),
        ht.2.lt_of_ne fun e => hte (Or.inr (by rw [e]; rfl))⟩
      exact ⟨hU hto, fun hG => hne ⟨t, hto, hG⟩⟩
    obtain ⟨t, ht, htG⟩ := hne
    have hl : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2.le
    have hr : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.le le_rfl
    have hleft : (Ioo a t ∩ α ⁻¹' G).Finite :=
      hfin.subset (inter_subset_inter_left _ (Ioo_subset_Ioo le_rfl ht.2.le))
    have hlt : ∀ {s : Set ℝ} (hs : s.Finite), s ⊆ Ioo a b ∩ α ⁻¹' G → t ∉ s →
        hs.toFinset.card < n := fun hs hsub hts => hn ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Set.Finite.toFinset_subset_toFinset.2 hsub)).2
        ⟨t, hfin.mem_toFinset.2 ⟨ht, htG⟩, fun e => hts (hs.mem_toFinset.1 e)⟩)
    have h₁ := ih _ (hlt hleft (inter_subset_inter_left _ (Ioo_subset_Ioo le_rfl ht.2.le))
      fun e => lt_irrefl _ e.1.2) h ht.1 (hc.mono hl) (hinj.mono hl) ha htG
      (hU.mono (Ioo_subset_Ioo le_rfl ht.2.le) Subset.rfl) hleft rfl
    have hsame : Ioo t b ∩ α ⁻¹' (G ∪ α '' Icc a t) ⊆ Ioo t b ∩ α ⁻¹' G := by
      rintro s ⟨hs, hsG | ⟨u, hu, hus⟩⟩
      · exact ⟨hs, hsG⟩
      · have := hinj (hl hu) (hr (Ioo_subset_Icc_self hs)) hus
        linarith [hu.2, hs.1]
    have hright : (Ioo t b ∩ α ⁻¹' (G ∪ α '' Icc a t)).Finite :=
      (hfin.subset (inter_subset_inter_left _ (Ioo_subset_Ioo ht.1.le le_rfl))).subset hsame
    have h₂ := ih _ (hlt hright (hsame.trans
      (inter_subset_inter_left _ (Ioo_subset_Ioo ht.1.le le_rfl))) fun e => lt_irrefl _ e.1.1)
      h₁ ht.2 (hc.mono hr) (hinj.mono hr) (Or.inl htG) (Or.inl hb)
      (hU.mono (Ioo_subset_Ioo ht.1.le le_rfl) Subset.rfl) hright rfl
    rwa [union_assoc, ← image_union, Icc_union_Icc_eq_Icc ht.1.le ht.2.le] at h₂

end

end DefectTQFT.Net
