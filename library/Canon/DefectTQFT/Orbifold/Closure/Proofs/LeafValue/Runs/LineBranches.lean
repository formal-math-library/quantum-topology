/-
Branches along lines over the heights.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.PathTimes
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.SlabEdges
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Arcs

/-!
# Branches along lines

A line over the heights of a slab, short of the faces of the cube, is a branch from edge to edge.
Lines in an order across give branches in this order, also at a face when the boundaries are
centred, and branches that cover the open slab cover it with its edges where these are steep.

## Main definitions

* `FurtherProofs.Orbifold.IsRowLines`: lines in an order across.
* `FurtherProofs.Orbifold.IsSteepLevel`: a level that no ribbon ends at or touches.
* `FurtherProofs.Orbifold.IsLineBranch`: the branch of a line.

## Main results

* `FurtherProofs.Orbifold.exists_lineBranch`: the branch.
* `FurtherProofs.Orbifold.isCoveredBy_of_open`: branches that cover a slab.
* `FurtherProofs.Orbifold.IsLineBranch.leftOn`: lines in order give branches in order.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {p q : ℝ} {c c' : C × Bool} {γ γ' : ℝ → ℝ × ℝ × ℝ}

/-- **Lines in an order**: over the heights of `I` each shows a ribbon with its letter and from
left to right they keep their order. -/
def IsRowLines (F : Figure C) (I : Set ℝ) (L : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ))) : Prop :=
  (∀ c ∈ L, ShowsThread F c.1 c.2 I) ∧ ∀ z ∈ I, L.Pairwise fun c c' => (c.2 z).2.1 < (c'.2 z).2.1

/-- At a steep level the ribbons pass at inner times and are not horizontal. -/
def IsSteepLevel (D : Diagram A B) (z : ℝ) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = z →
    s ∈ Ioo (0 : ℝ) 1 ∧ (deriv (D.strand r) s).2.2 ≠ 0

/-- The branch `β` runs along the line `γ` with the letter `c` from the height `p` to `q`. -/
structure IsLineBranch (β : Branch D) (c : C × Bool) (γ : ℝ → ℝ × ℝ × ℝ) (p q : ℝ) : Prop where
  letter : β.letter = c
  bottom : β.bottom = p
  top : β.top = q
  strand_eq : ∀ s ∈ Icc β.start β.stop, β.height s ∈ Ioo (0 : ℝ) 1 →
    D.strand β.ribbon s = γ (β.height s)
  exists_time : ∀ z ∈ Icc p q ∩ Ioo 0 1, ∃ s ∈ Icc β.start β.stop, D.strand β.ribbon s = γ z
  steep : ∀ s ∈ Icc β.start β.stop, (deriv (D.strand β.ribbon) s).2.2 ≠ 0

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Along a line over the heights the height has velocity one. -/
theorem ShowsThread.deriv_height {F : Figure C} {I : Set ℝ} (h : ShowsThread F c γ I) {z : ℝ}
    (hz : z ∈ I) (hI : UniqueDiffWithinAt ℝ I z) : (deriv γ z).2.2 = 1 := by
  have hd := ((h.1 z hz).1.differentiableAt (by simp)).hasDerivAt
  exact hI.eq_deriv _
    (hasFDerivAt_snd.comp_hasDerivAt z (hasFDerivAt_snd.comp_hasDerivAt z hd)).hasDerivWithinAt
    ((hasDerivWithinAt_id z I).congr (fun w hw => h.2 w hw) (h.2 z hz))

/-- A height strictly between two heights of the unit interval is inside. -/
theorem Ioo_subset_openUnit (hp : 0 ≤ p) (hq : q ≤ 1) :
    Ioo p q ⊆ Icc p q ∩ Ioo (0 : ℝ) 1 :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz, hp.trans_lt hz.1, hz.2.trans_le hq⟩

/-- **The branch of a line.** -/
theorem exists_lineBranch (hpq : p < q) (hp : 0 ≤ p) (hq : q ≤ 1)
    (h : ShowsThread D.figure c γ (Icc p q ∩ Ioo 0 1))
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc p q → D.graph.annular r = false) :
    ∃ β : Branch D, IsLineBranch β c γ p q := by
  set I := Icc p q ∩ Ioo (0 : ℝ) 1
  have hIo : Ioo p q ⊆ I := Ioo_subset_openUnit hp hq
  have hI : UniqueDiffOn ℝ I := (uniqueDiffOn_Icc hpq).inter isOpen_Ioo
  obtain ⟨m, hm⟩ : (Ioo p q).Nonempty := nonempty_Ioo.2 hpq
  obtain ⟨R, s₀, hs₀, e₀, -⟩ := h.1.exists_strand (hIo hm)
  have hRann : D.graph.annular R = false :=
    hann R s₀ hs₀ (by rw [e₀, h.2 m (hIo hm)]; exact Ioo_subset_Icc_self hm)
  have hsub : ∀ z ∈ I, ∀ w ∈ I, Icc z w ⊆ I := fun z hz w hw y hy =>
    ⟨⟨hz.1.1.trans hy.1, hy.2.trans hw.1.2⟩, hz.2.1.trans_le hy.1, hy.2.trans_lt hw.2.2⟩
  have hR : ∀ z ∈ I, ∃ s ∈ Icc (0 : ℝ) 1, D.strand R s = γ z := by
    intro z hz
    have hsub' : Icc (min z m) (max z m) ⊆ I := by
      rcases le_total z m with hzm | hzm
      · simpa [hzm] using hsub z hz m (hIo hm)
      · simpa [hzm] using hsub m (hIo hm) z hz
    obtain ⟨R', -, hR'⟩ := exists_pathRibbon (min_le_max (a := z) (b := m)) (h.1.mono hsub')
    obtain ⟨s', hs', e'⟩ := hR' m ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨rfl, -⟩ := D.strand_injective R' R s' s₀ hs' hs₀ (e'.trans e₀.symm)
    exact hR' z ⟨min_le_left _ _, le_max_left _ _⟩
  choose! τ hτ using hR
  have huniq : ∀ z ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, D.strand R s = γ z → τ z = s := fun z hz s hs e =>
    (strand_eq_of_not_annular hRann (hτ z hz).1 hs ((hτ z hz).2.trans e.symm)).2
  set u := c.2 == D.graph.dir R with hu
  have hσ : outward u = outward c.2 * outward (D.graph.dir R) := by
    rw [hu]
    generalize D.graph.dir R = e
    cases c.2 <;> cases e <;> simp [outward]
  have hσ2 : outward u * outward u = 1 := by cases u <;> simp [outward]
  set f := fun s => (D.strand R s).2.2 with hfdef
  have hfτ : ∀ z ∈ I, f (τ z) = z := fun z hz => by
    simp only [f, (hτ z hz).2, h.2 z hz]
  have hf : ∀ s, HasDerivAt f (deriv (D.strand R) s).2.2 s := fun s =>
    D.hasDerivAt_strand_height R s
  have hder : ∀ z ∈ Ioo p q, D.colouring.ribbon R = c.1 ∧ ContinuousAt τ z ∧
      0 < outward u * deriv τ z ∧ 0 < outward u * (deriv (D.strand R) (τ z)).2.2 := by
    intro z hz
    obtain ⟨v, hv⟩ : ∃ v, v ∈ Ioo p z := nonempty_Ioo.2 hz.1
    obtain ⟨w, hw⟩ : ∃ w, w ∈ Ioo z q := nonempty_Ioo.2 hz.2
    have hvw : Icc v w ⊆ I := fun y hy => hIo ⟨hv.1.trans_le hy.1, hy.2.trans_lt hw.2⟩
    obtain ⟨τ', hτ'⟩ := exists_pathTimes (hv.2.trans hw.1) (h.1.mono hvw) hRann
      fun t ht => ⟨τ t, hτ t (hvw ht)⟩
    have heq : τ =ᶠ[𝓝 z] τ' := eventually_of_mem (Icc_mem_nhds hv.2 hw.1) fun y hy =>
      huniq y (hvw hy) _ (hτ' y hy).2.1 (hτ' y hy).2.2.1
    obtain ⟨hc, -, -, hX, -, hpos, -⟩ := hτ' z ⟨hv.2.le, hw.1.le⟩
    have hd := (hc.congr_of_eventuallyEq heq).differentiableAt (by simp) |>.hasDerivAt
    have hpos' : 0 < outward u * deriv τ z := by rwa [hσ, heq.deriv_eq]
    refine ⟨hX, hd.continuousAt, hpos', ?_⟩
    have hone : (deriv (D.strand R) (τ z)).2.2 * deriv τ z = 1 :=
      ((hf (τ z)).comp z hd).unique ((hasDerivAt_id z).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) fun y hy => hfτ y (hIo hy)))
    refine (pos_iff_pos_of_mul_pos ?_).1 hpos'
    rw [show outward u * deriv τ z * (outward u * (deriv (D.strand R) (τ z)).2.2) = 1 by
      linear_combination (outward u * outward u) * hone + hσ2]
    exact one_pos
  set g := fun z => outward u * τ z
  have hcτ : ∀ z ∈ Ioo p q, ContinuousAt g z := fun z hz =>
    continuousAt_const.mul (hder z hz).2.1
  have hgc : ContinuousOn g (Ioo p q) := fun z hz => (hcτ z hz).continuousWithinAt
  have hgm : StrictMonoOn g (Ioo p q) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hgc fun z hz => ?_
    rw [interior_Ioo] at hz
    rw [deriv_const_mul_field]
    exact (hder z hz).2.2.1
  have hbd : ∀ z ∈ Ioo p q, g z ∈ Icc (-1 : ℝ) 1 := fun z hz => by
    obtain ⟨h₁, h₂⟩ := (hτ z (hIo hz)).1
    cases hu' : u <;> simp [g, hu', outward] <;> constructor <;> linarith
  have hbb : BddBelow (g '' Ioo p q) := ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact (hbd z hz).1⟩
  have hba : BddAbove (g '' Ioo p q) := ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (hbd z hz).2⟩
  set L₀ := sInf (g '' Ioo p q)
  set L₁ := sSup (g '' Ioo p q)
  have ht₀ : Tendsto g (𝓝[>] p) (𝓝 L₀) :=
    hgm.monotoneOn.tendsto_nhdsWithin_Ioo_right ⟨m, hm⟩ hbb
  have ht₁ : Tendsto g (𝓝[<] q) (𝓝 L₁) :=
    hgm.monotoneOn.tendsto_nhdsWithin_Ioo_left ⟨m, hm⟩ hba
  have hlim : ∀ {x L : ℝ} {l : Filter ℝ} [l.NeBot], Tendsto g l (𝓝 L) → l ≤ 𝓝[Ioo p q] x →
      outward u * L ∈ Icc (0 : ℝ) 1 ∧ f (outward u * L) = x ∧
        (x ∈ I → D.strand R (outward u * L) = γ x) := by
    intro x L l _ ht hl
    have hev : ∀ᶠ z in l, z ∈ Ioo p q := hl self_mem_nhdsWithin
    have hidl : Tendsto id l (𝓝 x) := hl.trans nhdsWithin_le_nhds
    have hτl : Tendsto τ l (𝓝 (outward u * L)) :=
      (ht.const_mul (outward u)).congr fun z => by simp only [g]; rw [← mul_assoc, hσ2, one_mul]
    refine ⟨isClosed_Icc.mem_of_tendsto hτl (hev.mono fun z hz => (hτ z (hIo hz)).1), ?_, ?_⟩
    · exact tendsto_nhds_unique ((hf _).continuousAt.tendsto.comp hτl)
        (hidl.congr' (hev.mono fun z hz => (hfτ z (hIo hz)).symm))
    · intro hx
      have hγ : Tendsto γ l (𝓝 (γ x)) := (h.1 x hx).1.continuousAt.tendsto.comp hidl
      exact tendsto_nhds_unique ((D.strand_contDiff R).continuous.continuousAt.tendsto.comp hτl)
        (hγ.congr' (hev.mono fun z hz => (hτ z (hIo hz)).2.symm))
  have hlp : 𝓝[>] p ≤ 𝓝[Ioo p q] p := by rw [nhdsWithin_Ioo_eq_nhdsGT hpq]
  have hlq : 𝓝[<] q ≤ 𝓝[Ioo p q] q := by rw [nhdsWithin_Ioo_eq_nhdsLT hpq]
  obtain ⟨hm₀, hp₀, he₀⟩ := hlim ht₀ hlp
  obtain ⟨hm₁, hq₁, he₁⟩ := hlim ht₁ hlq
  have hin : ∀ z ∈ Ioo p q, g z ∈ Ioo L₀ L₁ := fun z hz => by
    obtain ⟨v, hv⟩ : ∃ v, v ∈ Ioo p z := nonempty_Ioo.2 hz.1
    obtain ⟨w, hw⟩ : ∃ w, w ∈ Ioo z q := nonempty_Ioo.2 hz.2
    exact ⟨(csInf_le hbb (mem_image_of_mem g ⟨hv.1, hv.2.trans hz.2⟩)).trans_lt
        (hgm ⟨hv.1, hv.2.trans hz.2⟩ hz hv.2),
      (hgm hz ⟨hz.1.trans hw.1, hw.2⟩ hw.1).trans_le
        (le_csSup hba (mem_image_of_mem g ⟨hz.1.trans hw.1, hw.2⟩))⟩
  have hsurj : Ioo L₀ L₁ ⊆ g '' Ioo p q :=
    IsConnected.Ioo_csInf_csSup_subset ((isConnected_Ioo hpq).image g hgc) hbb hba
  have hL : L₀ < L₁ := (hin m hm).1.trans (hin m hm).2
  -- the times of the branch
  have htimes : ∀ s : ℝ, (s ∈ Icc (if u then L₀ else -L₁) (if u then L₁ else -L₀) ↔
      outward u * s ∈ Icc L₀ L₁) ∧ (s ∈ Ioo (if u then L₀ else -L₁) (if u then L₁ else -L₀) ↔
      outward u * s ∈ Ioo L₀ L₁) := fun s => by
    cases u <;> simp [outward]
    constructor <;> rw [and_comm] <;>
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hback : ∀ s, outward u * s ∈ Ioo L₀ L₁ → ∃ z ∈ Ioo p q, τ z = s := fun s hs => by
    obtain ⟨z, hz, e⟩ := hsurj hs
    exact ⟨z, hz, mul_left_cancel₀ (left_ne_zero_of_mul (hσ2 ▸ one_ne_zero)) e⟩
  let β : Branch D :=
    { ribbon := R
      start := if u then L₀ else -L₁
      stop := if u then L₁ else -L₀
      start_lt_stop := by cases u <;> simp [hL]
      subset := by
        refine Icc_subset_Icc ?_ ?_ <;> cases hu' : u <;> simp [hu', outward] at hm₀ hm₁ ⊢ <;>
          linarith [hm₀.1, hm₀.2, hm₁.1, hm₁.2]
      up := u
      height_deriv := fun s hs => by
        obtain ⟨z, hz, rfl⟩ := hback s ((htimes s).2.1 hs)
        exact (hder z hz).2.2.2 }
  have hcases : ∀ s ∈ Icc β.start β.stop, (∃ z ∈ Ioo p q, τ z = s) ∨
      s = outward u * L₀ ∨ s = outward u * L₁ := fun s hs => by
    obtain ⟨h₀, h₁⟩ := (htimes s).1.1 hs
    rcases h₀.eq_or_lt with e | h₀
    · refine Or.inr (Or.inl ?_)
      rw [e, ← mul_assoc, hσ2, one_mul]
    rcases h₁.eq_or_lt with e | h₁
    · refine Or.inr (Or.inr ?_)
      rw [← e, ← mul_assoc, hσ2, one_mul]
    · exact Or.inl (hback s ⟨h₀, h₁⟩)
  have hedge : ∀ {x : ℝ}, x ∈ Icc p q → ∀ {s}, s ∈ Icc (0 : ℝ) 1 → f s = x →
      (x ∈ I → D.strand R s = γ x) → (deriv (D.strand R) s).2.2 ≠ 0 :=
    fun {x} hx {s} hs hfs he => by
    by_cases hxI : x ∈ I
    · obtain ⟨r, s', hs', e', -, -, -, κ, hκ, hv⟩ := exists_strand_of_shows h.1 hxI
      obtain ⟨rfl, rfl⟩ := strand_eq_of_not_annular hRann hs' hs (e'.trans (he hxI).symm)
      rw [hv, Prod.smul_snd, Prod.smul_snd, h.deriv_height hxI (hI x hxI), smul_eq_mul, mul_one]
      exact fun h0 => by simp [h0] at hκ
    · refine deriv_height_ne_zero_of_face hs fun hm => hxI ⟨hx, ?_⟩
      rw [← hfs]
      exact hm
  refine ⟨β, ?_, ?_, ?_, fun s hs hs01 => ?_, fun z hz => ?_, fun s hs => ?_⟩
  · simp only [Branch.letter, Branch.sign, β, (hder m hm).1]
    refine Prod.ext rfl ?_
    show (if u then D.graph.dir R else !D.graph.dir R) = c.2
    rw [hu]
    cases c.2 <;> cases D.graph.dir R <;> rfl
  · refine Eq.trans ?_ hp₀
    cases hu' : u <;> simp [β, Branch.bottom, Branch.height, hu', outward, f]
  · refine Eq.trans ?_ hq₁
    cases hu' : u <;> simp [β, Branch.top, Branch.height, hu', outward, f]
  · show D.strand R s = γ (f s)
    rcases hcases s hs with ⟨z, hz, rfl⟩ | rfl | rfl
    · rw [hfτ z (hIo hz)]
      exact (hτ z (hIo hz)).2
    · rw [hp₀]
      exact he₀ ⟨left_mem_Icc.2 hpq.le, hp₀ ▸ hs01⟩
    · rw [hq₁]
      exact he₁ ⟨right_mem_Icc.2 hpq.le, hq₁ ▸ hs01⟩
  · by_cases hzo : z ∈ Ioo p q
    · exact ⟨τ z, (htimes _).1.2 (Ioo_subset_Icc_self (hin z hzo)), (hτ z hz).2⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hzo
    rcases hzo with hzo | hzo
    · obtain rfl : z = p := le_antisymm hzo hz.1.1
      refine ⟨_, (htimes _).1.2 ?_, he₀ hz⟩
      rw [← mul_assoc, hσ2, one_mul]
      exact left_mem_Icc.2 hL.le
    · obtain rfl : z = q := le_antisymm hz.1.2 hzo
      refine ⟨_, (htimes _).1.2 ?_, he₁ hz⟩
      rw [← mul_assoc, hσ2, one_mul]
      exact right_mem_Icc.2 hL.le
  · rcases hcases s hs with ⟨z, hz, rfl⟩ | rfl | rfl
    · intro h0
      have := (hder z hz).2.2.2
      rw [show (deriv (D.strand R) (τ z)).2.2 = 0 from h0, mul_zero] at this
      exact lt_irrefl _ this
    · exact hedge (left_mem_Icc.2 hpq.le) hm₀ hp₀ he₀
    · exact hedge (right_mem_Icc.2 hpq.le) hm₁ hq₁ he₁

/-- An edge of a slab in the unit interval is inside or a face. -/
theorem edge_cases (hpq : p < q) (hp : 0 ≤ p) (hq : q ≤ 1) {z : ℝ} (hz : z = p ∨ z = q) :
    z ∈ Ioo (0 : ℝ) 1 ∨ z = 0 ∧ p = 0 ∨ z = 1 ∧ q = 1 := by
  rcases hz with rfl | rfl
  · rcases hp.eq_or_lt with e | hlt
    · exact Or.inr (Or.inl ⟨e.symm, e.symm⟩)
    · exact Or.inl ⟨hlt, hpq.trans_le hq⟩
  · rcases hq.eq_or_lt with e | hlt
    · exact Or.inr (Or.inr ⟨e, e⟩)
    · exact Or.inl ⟨hp.trans_lt hpq, hlt⟩

/-- **Branches that cover an open slab cover the slab**, its inner edges being steep. -/
theorem isCoveredBy_of_open {ι : Type*} [Finite ι] (β : ι → Branch D) (hpq : p < q) (hp : 0 ≤ p)
    (hq : q ≤ 1) (hedge : ∀ z, z = p ∨ z = q → z ∈ Ioo (0 : ℝ) 1 → IsSteepLevel D z)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc p q → D.graph.annular r = false)
    (hopen : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Ioo p q →
      ∃ i, D.strand r s ∈ D.strand (β i).ribbon '' Icc (β i).start (β i).stop) :
    D.IsCoveredBy p q β := by
  intro r s hs hz
  have hK : IsClosed (⋃ i, D.strand (β i).ribbon '' Icc (β i).start (β i).stop) :=
    isClosed_iUnion_of_finite fun i =>
      (isCompact_Icc.image (D.strand_contDiff _).continuous).isClosed
  have hmem : D.strand r s ∈ ⋃ i, D.strand (β i).ribbon '' Icc (β i).start (β i).stop := by
    by_cases ho : (D.strand r s).2.2 ∈ Ioo p q
    · exact mem_iUnion.2 (hopen r s hs ho)
    have hz' : (D.strand r s).2.2 = p ∨ (D.strand r s).2.2 = q := by
      simp only [mem_Ioo, not_and_or, not_lt] at ho
      exact ho.imp (fun h => le_antisymm h hz.1) fun h => le_antisymm hz.2 h
    refine edge_point_mem hpq hK (fun r s hs h => mem_iUnion.2 (hopen r s hs h)) hs hz'
      ((edge_cases hpq hp hq hz').imp (fun h01 => hedge _ hz' h01 r s hs rfl) id)
  obtain ⟨i, s', hs', e⟩ := mem_iUnion.1 hmem
  obtain ⟨rfl, rfl⟩ := strand_eq_of_not_annular (hann r s hs hz) ((β i).subset hs') hs e
  exact ⟨i, rfl, hs'⟩

/-- At a centred face two points at one place across are one pass. -/
theorem eq_of_face (hA : A.IsCentred) (hB : B.IsCentred) {r r' : Fin D.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 ∉ Ioo (0 : ℝ) 1) (e : (D.strand r s).2 = (D.strand r' s').2) :
    r = r' ∧ s = s' ∧ ∃ b, s = level b := by
  have key : ∀ {r : Fin D.graph.ribbons} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (D.strand r s).2.2 ∉ Ioo (0 : ℝ) 1 → (D.strand r s).1 = 1 / 2 ∧
        ∃ b, D.graph.annular r = false ∧ s = level b := fun {r s} hs hz => by
    obtain ⟨b, hb, rfl⟩ : ∃ b, D.graph.IsFree (r, b) ∧ s = level b := by
      by_contra hn
      push Not at hn
      exact hz (D.strand_mem_openCube r s hs hn).2
    obtain ⟨top, a, ha, -, -, hp, -⟩ := D.free_end _ hb
    refine ⟨?_, b, hb.1, rfl⟩
    rw [hp]
    cases top
    · exact (hA a ha).1
    · exact (hB a ha).1
  obtain ⟨hx, b, hann, hb⟩ := key hs hz
  obtain ⟨hx', -⟩ := key hs' (by rwa [← e])
  obtain ⟨h₁, h₂⟩ := strand_eq_of_not_annular hann hs' hs (Prod.ext (hx'.trans hx.symm) e.symm)
  exact ⟨h₁.symm, h₂.symm, b, hb⟩

/-- **Lines in order give branches in order**, at a face as the boundaries are centred. -/
theorem IsLineBranch.leftOn (hA : A.IsCentred) (hB : B.IsCentred) {β β' : Branch D}
    (hβ : IsLineBranch β c γ p q) (hβ' : IsLineBranch β' c' γ' p q) (hpq : p < q) (hp : 0 ≤ p)
    (hq : q ≤ 1) (h : ∀ z ∈ Icc p q ∩ Ioo 0 1, (γ z).2.1 < (γ' z).2.1) :
    β.LeftOn (Icc p q) β' := by
  intro t ht t' ht' hz e
  by_cases h01 : β.height t ∈ Ioo (0 : ℝ) 1
  · have := h _ ⟨hz, h01⟩
    rwa [hβ.strand_eq t ht h01, hβ'.strand_eq t' ht' (e ▸ h01), e]
  obtain ⟨G, hG, hGt⟩ := β.exists_inverse (z := p) (z' := q) (by rw [hβ.bottom, hβ.top])
  obtain ⟨G', hG', hGt'⟩ := β'.exists_inverse (z := p) (z' := q) (by rw [hβ'.bottom, hβ'.top])
  have hlt : ∀ y ∈ Ioo p q,
      (D.strand β.ribbon (G y)).2.1 < (D.strand β'.ribbon (G' y)).2.1 := fun y hy => by
    have hy' := Ioo_subset_openUnit hp hq hy
    obtain ⟨m₁, e₁⟩ := hGt y hy'.1
    obtain ⟨m₂, e₂⟩ := hGt' y hy'.1
    rw [hβ.strand_eq _ m₁ (by rw [e₁]; exact hy'.2), hβ'.strand_eq _ m₂ (by rw [e₂]; exact hy'.2),
      e₁, e₂]
    exact h y hy'
  have hle : (D.strand β.ribbon t).2.1 ≤ (D.strand β'.ribbon t').2.1 := by
    obtain ⟨m₁, e₁⟩ := hGt _ hz
    obtain ⟨m₂, e₂⟩ := hGt' _ hz
    rw [← β.injOn m₁ ht e₁, ← β'.injOn m₂ ht' (e₂.trans e.symm)]
    refine ContinuousWithinAt.closure_le (by rw [closure_Ioo hpq.ne]; exact hz) ?_ ?_
      fun y hy => (hlt y hy).le
    · exact ((D.strand_contDiff _).continuous.snd.fst.comp_continuousOn hG _ hz).mono
        Ioo_subset_Icc_self
    · exact ((D.strand_contDiff _).continuous.snd.fst.comp_continuousOn hG' _ hz).mono
        Ioo_subset_Icc_self
  refine lt_of_le_of_ne hle fun ey => ?_
  obtain ⟨hr, rfl, b, hb⟩ := eq_of_face hA hB (β.subset ht) (β'.subset ht') h01
    (Prod.ext ey e.symm)
  -- then the branches share times near the face
  obtain ⟨v, hv, hv'⟩ : ∃ v, v ∈ Ioo β.start β.stop ∧ v ∈ Ioo β'.start β'.stop := by
    have k₁ := β.subset
    have k₂ := β'.subset
    rw [Icc_subset_Icc_iff β.start_lt_stop.le] at k₁
    rw [Icc_subset_Icc_iff β'.start_lt_stop.le] at k₂
    subst hb
    cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true, mem_Icc] at ht ht' <;>
      refine ⟨((max β.start β'.start) + (min β.stop β'.stop)) / 2, ?_⟩ <;>
      simp only [mem_Ioo] <;>
      constructor <;> constructor <;>
      cases max_cases β.start β'.start <;> cases min_cases β.stop β'.stop <;>
      linarith [β.start_lt_stop, β'.start_lt_stop]
  have hmid : ∀ {β : Branch D}, β.bottom = p → β.top = q → ∀ v ∈ Ioo β.start β.stop,
      β.height v ∈ Ioo p q := fun {β} eb et v hv => by
    have hm := β.height_mem (Ioo_subset_Icc_self hv)
    rw [eb, et] at hm
    refine ⟨hm.1.lt_of_ne fun ev => ?_, hm.2.lt_of_ne fun ev => ?_⟩
    · have := β.injOn (Ioo_subset_Icc_self hv)
        (by cases β.up <;> simp [β.start_lt_stop.le] : (if β.up then β.start else β.stop) ∈ _)
        (ev.symm.trans eb.symm)
      cases hu : β.up <;> simp [hu] at this <;> linarith [hv.1, hv.2]
    · have := β.injOn (Ioo_subset_Icc_self hv)
        (by cases β.up <;> simp [β.start_lt_stop.le] : (if β.up then β.stop else β.start) ∈ _)
        (ev.trans et.symm)
      cases hu : β.up <;> simp [hu] at this <;> linarith [hv.1, hv.2]
  have hw := Ioo_subset_openUnit hp hq (hmid hβ.bottom hβ.top v hv)
  have hsame : D.strand β'.ribbon v = D.strand β.ribbon v := by rw [hr]
  have e₂ : β'.height v = β.height v := congrArg (fun x => x.2.2) hsame
  have h₁ := hβ.strand_eq v (Ioo_subset_Icc_self hv) hw.2
  have h₂ := hβ'.strand_eq v (Ioo_subset_Icc_self hv') (e₂ ▸ hw.2)
  rw [e₂, hsame, h₁] at h₂
  exact (h _ hw).ne (congrArg (fun x => x.2.1) h₂)

end FurtherProofs.Orbifold

end
