/-
Strings that join all holes of a disc to its rim.
-/
import Canon.Lemmas.BarNatan.ArcPicture.HoleString
import Canon.Lemmas.BarNatan.ArcPicture.Strings
import Canon.Lemmas.Jordan.SpanningStrip

/-!
# Connected families of strings

Two discs with holes with the same rim carry strings with the same ends, and every hole is joined to
the rim through strings.  Then a homeomorphism of the plane that moves only points of the disc
carries the holes onto the holes, with their parameters, and the strings onto the strings.

The proof is by induction on the number of holes.  A string joins some hole to the rim, and the two
holes with this string may be supposed equal.  The rim, the hole and the two sides of a thin strip
along the string form a new rim, with one hole less.

## Main result

* `Jordan.IsStrings.exists_homeomorph`.
-/

open Set Metric Function Filter
open scoped Topology ComplexConjugate
open BordismPresentation.GenusZero (isOrientationPreservingAt_symm)

namespace Jordan

variable {κ ε : Type*}

/-- A homeomorphism which moves only points inside a Jordan curve preserves the orientation. -/
theorem isOrientationPreservingAt_of_fixes {J : Set ℂ} (hJ : IsCompact J) {G : ℂ ≃ₜ ℂ}
    (hG : ∀ z, z ∉ inside J → G z = z) (z : ℂ) : IsOrientationPreservingAt G z := by
  refine (isOrientationPreservingAt_or_conj G).resolve_right (fun h => ?_) z
  obtain ⟨R, hR⟩ := (isBounded_inside hJ).subset_closedBall 0
  obtain ⟨w, hw⟩ := nonempty_compl_closedBall 0 R
  refine Complex.not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id w)
    ((h w).congr ?_)
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with v hv
  rw [hG v fun h => hv (hR h), id]

/-- The curves `g i`, for `i` in `s`, bound disjoint closed domains inside the curve `J`, and the
`A e`, for `e` in `t`, are disjoint arcs from `p e` to `q e` between these curves. -/
private structure IsWeb (J : Set ℂ) (s : Finset κ) (t : Finset ε) (g : κ → Circle → ℂ)
    (A : ε → Set ℂ) (p q : ε → ℂ) : Prop where
  continuous : ∀ i ∈ s, Continuous (g i)
  injective : ∀ i ∈ s, Injective (g i)
  cell_subset : ∀ i ∈ s, cell (range (g i)) ⊆ inside J
  disjoint_cell : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (cell (range (g i))) (cell (range (g j)))
  isArc : ∀ e ∈ t, IsArc (A e) (p e) (q e)
  inner : ∀ e ∈ t, ∀ z ∈ A e, z = p e ∨ z = q e ∨ z ∈ inside J ∧ ∀ i ∈ s, z ∉ cell (range (g i))
  ends : ∀ e ∈ t, ∀ z, z = p e ∨ z = q e → z ∈ J ∨ ∃ i ∈ s, z ∈ range (g i)
  disjoint : ∀ e ∈ t, ∀ f ∈ t, e ≠ f → Disjoint (A e) (A f)

namespace IsWeb

variable {J : Set ℂ} {s : Finset κ} {t : Finset ε} {g : κ → Circle → ℂ} {A : ε → Set ℂ}
  {p q : ε → ℂ}

/-- The image under a homeomorphism that moves only points inside `J`. -/
private theorem image (h : IsWeb J s t g A p q) {G : ℂ ≃ₜ ℂ} (hG : ∀ z, z ∉ inside J → G z = z) :
    IsWeb J s t (fun i => G ∘ g i) (fun e => G '' A e) (G ∘ p) (G ∘ q) := by
  have hin : ∀ z, G z ∈ inside J ↔ z ∈ inside J := fun z => by
    by_cases hz : z ∈ inside J
    · refine iff_of_true (by_contra fun h => ?_) hz
      exact h (by rwa [G.injective (hG _ h)])
    · rw [hG z hz]
  have hr : ∀ i, cell (range (G ∘ g i)) = G '' cell (range (g i)) := fun i => by
    rw [range_comp, cell_image]
  refine ⟨fun i hi => G.continuous.comp (h.continuous i hi),
    fun i hi => G.injective.comp (h.injective i hi), fun i hi => ?_, fun i hi j hj hij => ?_,
    fun e he => (h.isArc e he).image G.continuous.continuousOn G.injective.injOn,
    fun e he => ?_, fun e he => ?_,
    fun e he f hf hef => (disjoint_image_iff G.injective).2 (h.disjoint e he f hf hef)⟩
  · rw [hr]
    rintro _ ⟨z, hz, rfl⟩
    exact (hin z).2 (h.cell_subset i hi hz)
  · rw [hr, hr]
    exact (disjoint_image_iff G.injective).2 (h.disjoint_cell i hi j hj hij)
  · rintro _ ⟨z, hz, rfl⟩
    refine (h.inner e he z hz).imp (congrArg G) (Or.imp (congrArg G) fun hz => ?_)
    exact ⟨(hin z).2 hz.1, fun i hi => by
      rw [hr, G.injective.mem_set_image]
      exact hz.2 i hi⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := G.surjective z
    refine (h.ends e he w (hz.imp (fun h => G.injective h) fun h => G.injective h)).imp
      (fun hw => ?_) fun ⟨i, hi, ζ, hζ⟩ => ⟨i, hi, ζ, congrArg G hζ⟩
    rwa [hG w fun h => disjoint_left.1 (disjoint_inside J) h hw]

variable [DecidableEq κ] [DecidableEq ε] {i₀ : κ} {e₀ : ε}

/-- The strings other than `e₀` and the holes other than `i₀` form a compact set between the curves
`J` and `g i₀`, off the string `e₀` if this joins the two curves. -/
private theorem rest (h : IsWeb J s t g A p q) (hi₀ : i₀ ∈ s) (he₀ : e₀ ∈ t)
    (hends : ∀ z, z = p e₀ ∨ z = q e₀ → z ∈ J ∨ z ∈ range (g i₀)) :
    IsCompact ((⋃ e ∈ t.erase e₀, A e) ∪ ⋃ i ∈ s.erase i₀, cell (range (g i))) ∧
      ((⋃ e ∈ t.erase e₀, A e) ∪ ⋃ i ∈ s.erase i₀, cell (range (g i))) ⊆
        cell J \ inside (range (g i₀)) ∧
      Disjoint ((⋃ e ∈ t.erase e₀, A e) ∪ ⋃ i ∈ s.erase i₀, cell (range (g i))) (A e₀) := by
  have hin : ∀ i ∈ s, ∀ z ∈ cell (range (g i)), z ∉ J := fun i hi z hz hzJ =>
    disjoint_left.1 (disjoint_inside J) (h.cell_subset i hi hz) hzJ
  have hmem : ∀ z, (z ∈ J ∨ ∃ i ∈ s, z ∈ range (g i)) → z ∈ cell J \ inside (range (g i₀)) := by
    rintro z (hz | ⟨i, hi, hz⟩)
    · exact ⟨Or.inr hz, fun h' => hin i₀ hi₀ z (Or.inl h') hz⟩
    · refine ⟨Or.inl (h.cell_subset i hi (Or.inr hz)), fun h' => ?_⟩
      by_cases hii : i = i₀
      · subst hii
        exact disjoint_left.1 (disjoint_inside _) h' hz
      · exact disjoint_left.1 (h.disjoint_cell i hi i₀ hi₀ hii) (Or.inr hz) (Or.inl h')
  refine ⟨?_, ?_, ?_⟩
  · refine ((t.erase e₀).isCompact_biUnion fun e he =>
      (h.isArc e (Finset.mem_of_mem_erase he)).isCompact).union
        ((s.erase i₀).isCompact_biUnion fun i hi => ?_)
    have hi := Finset.mem_of_mem_erase hi
    exact IsJordanCurve.isCompact_cell ⟨g i, h.continuous i hi, h.injective i hi, rfl⟩
  · rintro z (hz | hz) <;> obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz
    · have he := Finset.mem_of_mem_erase he
      rcases h.inner e he z hz with hz | hz | ⟨hz, hz'⟩
      · exact hmem z (h.ends e he z (Or.inl hz))
      · exact hmem z (h.ends e he z (Or.inr hz))
      · exact ⟨Or.inl hz, fun h' => hz' i₀ hi₀ (Or.inl h')⟩
    · rw [Finset.mem_erase] at he
      exact ⟨Or.inl (h.cell_subset e he.2 hz), fun h' =>
        disjoint_left.1 (h.disjoint_cell e he.2 i₀ hi₀ he.1) hz (Or.inl h')⟩
  · refine disjoint_left.2 ?_
    rintro z (hz | hz) hz₀ <;> obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz <;>
      rw [Finset.mem_erase] at he
    · exact disjoint_left.1 (h.disjoint e he.2 e₀ he₀ he.1) hz hz₀
    · have key : z = p e₀ ∨ z = q e₀ → False := fun hz' => by
        rcases hends z hz' with h' | h'
        · exact hin e he.2 z hz h'
        · exact disjoint_left.1 (h.disjoint_cell e he.2 i₀ hi₀ he.1) hz (Or.inr h')
      rcases h.inner e₀ he₀ z hz₀ with hz' | hz' | ⟨-, hz'⟩
      · exact key (Or.inl hz')
      · exact key (Or.inr hz')
      · exact hz' e he.2 hz

omit [DecidableEq κ] [DecidableEq ε] in
/-- A point of the old rim or of the hole `i₀` lies on the new rim. -/
private theorem end_mem {J' C : Set ℂ}
    (hJ' : inside J' ⊆ (inside J \ cell (range (g i₀))) \ A e₀)
    (hC : C ⊆ inside J' ∪ J' ∩ (J ∪ range (g i₀))) {z : ℂ} (hz : z ∈ C)
    (h : z ∈ J ∨ z ∈ range (g i₀)) : z ∈ J' := by
  refine (hC hz).elim (fun h' => ?_) fun h' => h'.1
  obtain ⟨⟨h1, h2⟩, -⟩ := hJ' h'
  rcases h with h | h
  · exact absurd h (disjoint_left.1 (disjoint_inside J) h1)
  · exact absurd (Or.inr h) h2

/-- The new rim runs along the curves `J` and `g i₀` and the string `e₀`. -/
private theorem erase (h : IsWeb J s t g A p q) (hi₀ : i₀ ∈ s) {J' C : Set ℂ}
    (hJ' : inside J' ⊆ (inside J \ cell (range (g i₀))) \ A e₀)
    (hC : C ⊆ inside J' ∪ J' ∩ (J ∪ range (g i₀)))
    (hsub : ((⋃ e ∈ t.erase e₀, A e) ∪ ⋃ i ∈ s.erase i₀, cell (range (g i))) ⊆ C) :
    IsWeb J' (s.erase i₀) (t.erase e₀) g A p q := by
  have hCJ' : ∀ z ∈ C, z ∉ J → z ∉ range (g i₀) → z ∈ inside J' := fun z hz h1 h2 =>
    (hC hz).resolve_right fun h' => h'.2.elim h1 h2
  have hin : ∀ z ∈ inside J, z ∉ J := fun z hz => disjoint_left.1 (disjoint_inside J) hz
  refine ⟨fun i hi => h.continuous i (Finset.mem_of_mem_erase hi),
    fun i hi => h.injective i (Finset.mem_of_mem_erase hi), fun i hi z hz => ?_,
    fun i hi j hj => h.disjoint_cell i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj),
    fun e he => h.isArc e (Finset.mem_of_mem_erase he), fun e he z hz => ?_, fun e he z hz => ?_,
    fun e he f hf => h.disjoint e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)⟩
  · have hi' := Finset.mem_erase.1 hi
    exact hCJ' z (hsub (Or.inr (mem_iUnion₂.2 ⟨i, hi, hz⟩))) (hin z (h.cell_subset i hi'.2 hz))
      fun h' => disjoint_left.1 (h.disjoint_cell i hi'.2 i₀ hi₀ hi'.1) hz (Or.inr h')
  · refine (h.inner e (Finset.mem_of_mem_erase he) z hz).imp_right (Or.imp_right fun hz' => ?_)
    exact ⟨hCJ' z (hsub (Or.inl (mem_iUnion₂.2 ⟨e, he, hz⟩))) (hin z hz'.1)
      fun h' => hz'.2 i₀ hi₀ (Or.inr h'), fun i hi => hz'.2 i (Finset.mem_of_mem_erase hi)⟩
  · have he' := Finset.mem_of_mem_erase he
    have hzC : z ∈ C := hsub (Or.inl (mem_iUnion₂.2 ⟨e, he, by
      rcases hz with rfl | rfl
      exacts [(h.isArc e he').left_mem, (h.isArc e he').right_mem]⟩))
    rcases h.ends e he' z hz with hz | ⟨i, hi, hz⟩
    · exact Or.inl (end_mem hJ' hC hzC (Or.inl hz))
    · by_cases hii : i = i₀
      · exact Or.inl (end_mem hJ' hC hzC (Or.inr (hii ▸ hz)))
      · exact Or.inr ⟨i, Finset.mem_erase.2 ⟨hii, hi⟩, hz⟩

end IsWeb

/-- The point `x` of one picture and the point `x'` of another one are the same point of the rim or
points of holes with the same index and parameter. -/
private def IsMatch (J : Set ℂ) (s : Finset κ) (g g' : κ → Circle → ℂ) (x x' : ℂ) : Prop :=
  x ∈ J ∧ x' = x ∨ ∃ i ∈ s, ∃ ζ, x = g i ζ ∧ x' = g' i ζ

/-- No holes: the strings are crosscuts. -/
private theorem exists_homeomorph_of_empty {J : Set ℂ} {t : Finset ε} {g g' : κ → Circle → ℂ}
    {A A' : ε → Set ℂ} {p q p' q' : ε → ℂ} (hJ : IsJordanCurve J) (h : IsWeb J ∅ t g A p q)
    (h' : IsWeb J ∅ t g' A' p' q')
    (hm : ∀ e ∈ t, IsMatch J ∅ g g' (p e) (p' e) ∧ IsMatch J ∅ g g' (q e) (q' e)) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → F z = z) ∧ ∀ e ∈ t, F '' A e = A' e := by
  have hp : ∀ e ∈ t, p e ∈ J ∧ p' e = p e := fun e he => by simpa [IsMatch] using (hm e he).1
  have hq : ∀ e ∈ t, q e ∈ J ∧ q' e = q e := fun e he => by simpa [IsMatch] using (hm e he).2
  have key : ∀ {g : κ → Circle → ℂ} {A : ε → Set ℂ} {p' q' : ε → ℂ}, IsWeb J ∅ t g A p' q' →
      (∀ e ∈ t, p' e = p e) → (∀ e ∈ t, q' e = q e) → IsTripodFamily J t ∅ A A p q p p :=
    fun h hp' hq' =>
      { subset := by simp
        isArc := fun e he => by rw [← hp' e he, ← hq' e he]; exact h.isArc e he
        arc_subset := fun e he z hz => by
          rw [← hp' e he, ← hq' e he]
          rcases h.inner e he z hz with hz | hz | hz
          exacts [Or.inr (Or.inl hz), Or.inr (Or.inr hz), Or.inl hz.1]
        left_mem := fun e he => (hp e he).1
        right_mem := fun e he => (hq e he).1
        leg := by simp
        leg_subset := by simp
        leg_mem := by simp
        inter := by simp
        disjoint := h.disjoint
        disjoint_leg := by simp
        disjoint_legs := by simp }
  obtain ⟨F, hF, hFA, -⟩ := exists_homeomorph_of_tripods hJ (key h (fun _ _ => rfl) fun _ _ => rfl)
    (key h' (fun e he => (hp e he).2) fun e he => (hq e he).2)
  exact ⟨F, hF, hFA⟩

/-- A string with one end on the holes joins a hole to the rim, in both pictures alike. -/
private theorem exists_string {J : Set ℂ} {s : Finset κ} {t : Finset ε} {g g' : κ → Circle → ℂ}
    {A A' : ε → Set ℂ} {p q p' q' : ε → ℂ} (h : IsWeb J s t g A p q) (h' : IsWeb J s t g' A' p' q')
    {e : ε} (he : e ∈ t) (hp : IsMatch J s g g' (p e) (p' e)) (hq : IsMatch J s g g' (q e) (q' e))
    (hc : ¬((∃ i ∈ s, p e ∈ range (g i)) ↔ ∃ i ∈ s, q e ∈ range (g i))) :
    ∃ i ∈ s, ∃ ζ, ∃ z ∈ J, IsArc (A e) (g i ζ) z ∧ IsArc (A' e) (g' i ζ) z ∧
      (∀ x, x = p e ∨ x = q e → x = g i ζ ∨ x = z) ∧
      ∀ x, x = p' e ∨ x = q' e → x = g' i ζ ∨ x = z := by
  have hA := h.isArc e he
  have hA' := h'.isArc e he
  have hn : ∀ z ∈ J, ¬∃ i ∈ s, z ∈ range (g i) := fun z hz ⟨i, hi, hzi⟩ =>
    disjoint_left.1 (disjoint_inside J) (h.cell_subset i hi (Or.inr hzi)) hz
  rcases hp with ⟨hp, hp'⟩ | ⟨i, hi, ζ, hp, hp'⟩ <;>
    rcases hq with ⟨hq, hq'⟩ | ⟨j, hj, ξ, hq, hq'⟩
  · exact absurd (iff_of_false (hn _ hp) (hn _ hq)) hc
  · exact ⟨j, hj, ξ, p e, hp, hq ▸ hA.symm, hq' ▸ hp' ▸ hA'.symm,
      fun x hx => hx.symm.imp_left fun h => h.trans hq,
      fun x hx => hx.symm.imp (fun h => h.trans hq') fun h => h.trans hp'⟩
  · exact ⟨i, hi, ζ, q e, hq, hp ▸ hA, hp' ▸ hq' ▸ hA', fun x hx => hx.imp_left fun h => h.trans hp,
      fun x hx => hx.imp (fun h => h.trans hp') fun h => h.trans hq'⟩
  · exact absurd (iff_of_true ⟨i, hi, ζ, hp.symm⟩ ⟨j, hj, ξ, hq.symm⟩) hc

open Classical in
private theorem exists_homeomorph_of_webs (n : ℕ) : ∀ {J : Set ℂ} {s : Finset κ} {t : Finset ε}
    {g g' : κ → Circle → ℂ} {A A' : ε → Set ℂ} {p q p' q' : ε → ℂ}, s.card = n → IsJordanCurve J →
    IsWeb J s t g A p q → IsWeb J s t g' A' p' q' →
    (∀ e ∈ t, IsMatch J s g g' (p e) (p' e) ∧ IsMatch J s g g' (q e) (q' e)) →
    (∀ i ∈ s, ∃ H : ℂ ≃ₜ ℂ, (∀ z, IsOrientationPreservingAt H z) ∧ ∀ ζ, H (g i ζ) = g' i ζ) →
    (∀ S ⊆ s, S.Nonempty →
      ∃ e ∈ t, ¬((∃ i ∈ S, p e ∈ range (g i)) ↔ ∃ i ∈ S, q e ∈ range (g i))) →
    ∃ F : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → F z = z) ∧ (∀ i ∈ s, ∀ ζ, F (g i ζ) = g' i ζ) ∧
      ∀ e ∈ t, F '' A e = A' e := by
  induction n with
  | zero =>
    intro J s t g g' A A' p q p' q' hs hJ h h' hm _ _
    obtain rfl := Finset.card_eq_zero.1 hs
    obtain ⟨F, hF, hFA⟩ := exists_homeomorph_of_empty hJ h h' hm
    exact ⟨F, hF, by simp, hFA⟩
  | succ n ih =>
    intro J s t g g' A A' p q p' q' hs hJ h h' hm hor hc
    obtain ⟨e₀, he₀, hce₀⟩ := hc s Subset.rfl (Finset.card_pos.1 (by omega))
    obtain ⟨i₀, hi₀, ζ₀, z₀, hz₀, hL, hL', hends, hends'⟩ :=
      exists_string h h' he₀ (hm e₀ he₀).1 (hm e₀ he₀).2 hce₀
    -- make the hole `i₀` and the string `e₀` equal
    have hr : range (g i₀) ⊆ inside J := subset_union_right.trans (h.cell_subset i₀ hi₀)
    have hr' : range (g' i₀) ⊆ inside J := subset_union_right.trans (h'.cell_subset i₀ hi₀)
    have hLs : A e₀ ⊆ inside J ∩ outside (range (g i₀)) ∪ {g i₀ ζ₀, z₀} := fun z hz => by
      rcases h.inner e₀ he₀ z hz with hz | hz | hz
      exacts [Or.inr (hends z (Or.inl hz)), Or.inr (hends z (Or.inr hz)),
        Or.inl ⟨hz.1, compl_cell (range (g i₀)) ▸ hz.2 i₀ hi₀⟩]
    have hLs' : A' e₀ ⊆ inside J ∩ outside (range (g' i₀)) ∪ {g' i₀ ζ₀, z₀} := fun z hz => by
      rcases h'.inner e₀ he₀ z hz with hz | hz | hz
      exacts [Or.inr (hends' z (Or.inl hz)), Or.inr (hends' z (Or.inr hz)),
        Or.inl ⟨hz.1, compl_cell (range (g' i₀)) ▸ hz.2 i₀ hi₀⟩]
    obtain ⟨H, hH, hHγ⟩ := hor i₀ hi₀
    obtain ⟨G, hG, hGγ, hGL⟩ := exists_homeomorph_hole_string (h.continuous i₀ hi₀)
      (h.injective i₀ hi₀) (h'.continuous i₀ hi₀) hJ hr hr' hz₀ hL hLs hL' hLs' hH hHγ
    have hGi : G ∘ g i₀ = g' i₀ := funext hGγ
    have hGJ : ∀ z ∈ J, G z = z := fun z hz => hG z fun h =>
      disjoint_left.1 (disjoint_inside J) h hz
    have h₁ := h.image hG
    -- the new rim
    have R₁ := h₁.rest hi₀ he₀ (fun z hz => by
      obtain ⟨w, rfl⟩ := G.surjective z
      rcases hends w (hz.imp (fun h => G.injective h) fun h => G.injective h) with rfl | rfl
      · exact Or.inr ⟨ζ₀, rfl⟩
      · exact Or.inl ((hGJ _ hz₀).symm ▸ hz₀))
    have R' := h'.rest hi₀ he₀ (fun z hz => by
      rcases hends' z hz with rfl | rfl
      · exact Or.inr ⟨ζ₀, rfl⟩
      · exact Or.inl hz₀)
    rw [hGi] at R₁
    obtain ⟨J', hJ', hin, hC⟩ := exists_isJordanCurve_off_arc (h'.continuous i₀ hi₀)
      (h'.injective i₀ hi₀) hJ hr' hz₀ hL' hLs' (R₁.1.union R'.1) (union_subset R₁.2.1 R'.2.1)
      (disjoint_union_left.2 ⟨hGL ▸ R₁.2.2, R'.2.2⟩)
    have hm₁ : ∀ x x', IsMatch J s g g' x x' →
        (G x ∈ ⋃ e ∈ t.erase e₀, G '' A e) →
        IsMatch J' (s.erase i₀) (fun i => G ∘ g i) g' (G x) x' := by
      rintro x x' (⟨hx, rfl⟩ | ⟨i, hi, ζ, rfl, rfl⟩) hxA
      · rw [hGJ _ hx] at hxA ⊢
        exact Or.inl ⟨IsWeb.end_mem hin hC (Or.inl (Or.inl hxA)) (Or.inl hx), rfl⟩
      · by_cases hii : i = i₀
        · subst hii
          rw [hGγ] at hxA ⊢
          exact Or.inl ⟨IsWeb.end_mem hin hC (Or.inl (Or.inl hxA)) (Or.inr ⟨ζ, rfl⟩), rfl⟩
        · exact Or.inr ⟨i, Finset.mem_erase.2 ⟨hii, hi⟩, ζ, rfl, rfl⟩
    obtain ⟨F, hF, hFg, hFA⟩ := ih (s := s.erase i₀) (t := t.erase e₀)
      (by rw [Finset.card_erase_of_mem hi₀, hs]; rfl) hJ'
      (h₁.erase hi₀ (by simpa only [hGi, hGL] using hin) (by simpa only [hGi] using hC)
        subset_union_left)
      (h'.erase hi₀ hin hC subset_union_right)
      (fun e he => by
        have he' := Finset.mem_of_mem_erase he
        exact ⟨hm₁ _ _ (hm e he').1 (mem_iUnion₂.2 ⟨e, he, mem_image_of_mem G
          (h.isArc e he').left_mem⟩), hm₁ _ _ (hm e he').2 (mem_iUnion₂.2 ⟨e, he,
          mem_image_of_mem G (h.isArc e he').right_mem⟩)⟩)
      (fun i hi => by
        obtain ⟨H, hH, hHg⟩ := hor i (Finset.mem_of_mem_erase hi)
        exact ⟨G.symm.trans H, fun z => (hH _).comp (isOrientationPreservingAt_symm
          (isOrientationPreservingAt_of_fixes hJ.isCompact hG) z), fun ζ => by simp [hHg]⟩)
      (fun S hS hSne => by
        obtain ⟨e, he, hce⟩ := hc S (hS.trans (s.erase_subset i₀)) hSne
        have hn : ∀ z, z = g i₀ ζ₀ ∨ z = z₀ → ¬∃ i ∈ S, z ∈ range (g i) := by
          rintro z hz ⟨i, hi, hzi⟩
          obtain ⟨hii, his⟩ := Finset.mem_erase.1 (hS hi)
          rcases hz with rfl | rfl
          · exact disjoint_left.1 (h.disjoint_cell i his i₀ hi₀ hii) (Or.inr hzi)
              (Or.inr ⟨ζ₀, rfl⟩)
          · exact disjoint_left.1 (disjoint_inside J) (h.cell_subset i his (Or.inr hzi)) hz₀
        refine ⟨e, Finset.mem_erase.2 ⟨fun hee => hce ?_, he⟩, ?_⟩
        · subst hee
          exact iff_of_false (hn _ (hends _ (Or.inl rfl))) (hn _ (hends _ (Or.inr rfl)))
        · simpa only [comp_apply, range_comp, G.injective.mem_set_image] using hce)
    have hF' : ∀ z, z ∈ cell (range (g' i₀)) ∨ z ∈ A' e₀ → F z = z := fun z hz =>
      hF z fun h' => hz.elim (hin h').1.2 (hin h').2
    refine ⟨G.trans F, fun z hz => ?_, fun i hi ζ => ?_, fun e he => ?_⟩
    · show F (G z) = z
      rw [hG z hz, hF z fun h' => hz (hin h').1.1]
    · by_cases hii : i = i₀
      · subst hii
        show F (G (g i ζ)) = _
        rw [hGγ, hF' _ (Or.inl (Or.inr ⟨ζ, rfl⟩))]
      · exact hFg i (Finset.mem_erase.2 ⟨hii, hi⟩) ζ
    · have hFG : G.trans F '' A e = F '' (G '' A e) := image_comp F G (A e)
      rw [hFG]
      by_cases hee : e = e₀
      · subst hee
        rw [hGL]
        exact (image_congr fun z hz => hF' z (Or.inr hz)).trans (image_id _)
      · exact hFA e (Finset.mem_erase.2 ⟨hee, he⟩)

namespace IsStrings

variable {g g' : Option κ → Circle → ℂ} {A A' : ε → Set ℂ} {a b : ε → Option κ × Circle}

/-- The point of a place lies on one circle only. -/
private theorem mem_range_iff (h : IsStrings g A a b) (x : Option κ × Circle) (i : κ) :
    g x.1 x.2 ∈ range (g (some i)) ↔ x.1 = some i := by
  refine ⟨fun hx => ?_, fun hx => hx ▸ mem_range_self x.2⟩
  obtain ⟨_ | j, t⟩ := x
  · exact absurd (mem_range_self t) (disjoint_left.1 (disjoint_inside _)
      (h.cell_subset i (Or.inr hx)))
  · by_contra hn
    exact disjoint_left.1 (h.disjoint_cell fun e : j = i => hn (congrArg some e))
      (Or.inr (mem_range_self t)) (Or.inr hx)

private theorem isWeb [Fintype κ] [Fintype ε] (h : IsStrings g A a b) :
    IsWeb (range (g none)) Finset.univ Finset.univ (fun i => g (some i)) A
      (fun e => g (a e).1 (a e).2) (fun e => g (b e).1 (b e).2) := by
  refine ⟨fun i _ => h.continuous _, fun i _ => h.injective _, fun i _ => h.cell_subset i,
    fun i _ j _ hij => h.disjoint_cell hij, fun e _ => h.isArc e, fun e _ z hz => ?_,
    fun e _ z hz => ?_, fun e _ f _ hef => h.disjoint hef⟩
  · by_cases hz' : z ∈ ({g (a e).1 (a e).2, g (b e).1 (b e).2} : Set ℂ)
    · exact hz'.imp_right Or.inl
    · obtain ⟨h1, h2⟩ := h.inner e ⟨hz, hz'⟩
      exact Or.inr (Or.inr ⟨h1, fun i _ hi => h2 (mem_iUnion.2 ⟨i, hi⟩)⟩)
  · have key : ∀ x : Option κ × Circle, z = g x.1 x.2 →
        z ∈ range (g none) ∨ ∃ i ∈ Finset.univ, z ∈ range (g (some i)) := by
      rintro ⟨_ | i, t⟩ rfl
      exacts [Or.inl ⟨t, rfl⟩, Or.inr ⟨i, Finset.mem_univ i, t, rfl⟩]
    exact hz.elim (key _) (key _)

/-- **Connected families of strings.**  Two discs with holes have the same rim, with its parameters,
and their strings have the same ends.  For every hole the parameters run in the same direction, and
every set of holes is left by some string.  Then a homeomorphism of the plane that moves only points
of the open disc carries the holes onto the holes, with their parameters, and the strings onto the
strings. -/
theorem exists_homeomorph [Finite κ] [Finite ε] (h : IsStrings g A a b) (h' : IsStrings g' A' a b)
    (hg : g none = g' none)
    (hor : ∀ i, ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside (range (g none)) → H z = z) ∧
      ∀ t, H (g (some i) t) = g' (some i) t)
    (hc : ∀ S : Set (Option κ), S.Nonempty → none ∉ S → ∃ e, ¬((a e).1 ∈ S ↔ (b e).1 ∈ S)) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside (range (g none)) → F z = z) ∧
      (∀ i t, F (g (some i) t) = g' (some i) t) ∧ ∀ e, F '' A e = A' e := by
  cases nonempty_fintype κ
  cases nonempty_fintype ε
  have hJ : IsJordanCurve (range (g none)) := ⟨_, h.continuous none, h.injective none, rfl⟩
  have hm : ∀ x : Option κ × Circle, IsMatch (range (g none)) Finset.univ (fun i => g (some i))
      (fun i => g' (some i)) (g x.1 x.2) (g' x.1 x.2) := by
    rintro ⟨_ | i, t⟩
    · exact Or.inl ⟨⟨t, rfl⟩, by rw [hg]⟩
    · exact Or.inr ⟨i, Finset.mem_univ i, t, rfl, rfl⟩
  obtain ⟨F, hF, hFg, hFA⟩ := exists_homeomorph_of_webs _ rfl hJ h.isWeb (hg ▸ h'.isWeb)
    (fun e _ => ⟨hm (a e), hm (b e)⟩)
    (fun i _ => by
      obtain ⟨H, hH, hHg⟩ := hor i
      exact ⟨H, isOrientationPreservingAt_of_fixes hJ.isCompact hH, hHg⟩)
    (fun S _ hS => by
      obtain ⟨e, he⟩ := hc (some '' (S : Set κ)) (hS.to_set.image some) (by simp)
      refine ⟨e, Finset.mem_univ e, fun hiff => he ?_⟩
      simp only [h.mem_range_iff] at hiff
      have key : ∀ x : Option κ × Circle, x.1 ∈ some '' (S : Set κ) ↔ ∃ i ∈ S, x.1 = some i :=
        fun x => ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩⟩
      rw [key, key, hiff])
  exact ⟨F, hF, fun i => hFg i (Finset.mem_univ i), fun e => hFA e (Finset.mem_univ e)⟩

end IsStrings

end Jordan
