/-
A system of circles with one extreme in-tree at every root is a tree of circles.
-/
import Canon.Lemmas.Combinatorics.CircleOutTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Systems of circles with unique extreme in-trees

If a system of circles has, at every root and for both kinds of edges, only one in-tree that
attains the bound of `OutTree.card_sideCircles_le`, then two crossings of one circle whose far
ends are joined away from it have the same far end (`OutTree.eq_of_unique`), so the graph of the
circles, parallel crossings merged, is a tree (`OutTree.isTree_of_unique`).  This applies when
the extreme coefficients of the tree polynomials are units (`OutTree.isTree_of_isUnit_coeff`).

The proof grows a partial tree that stays off a circle `L` with two far ends.  When it is stuck,
either two different crossings may open `L`, which gives two extreme trees, or a circle not yet
reached has two far ends in the same way, and the growth goes on.
-/

namespace OutTree

variable {X C : Type*} {endp : X → Bool → C} {tgt : Bool → X → X}

/-- A path either avoids a point or enters it last from a point reached without it. -/
theorem exists_last_step {R : C → C → Prop} {a y : C} (h : Relation.ReflTransGen R a y) (z : C) :
    z = a ∨ (y ≠ z ∧ Relation.ReflTransGen (fun u v => u ≠ z ∧ v ≠ z ∧ R u v) a y) ∨
      ∃ c, c ≠ z ∧ R c z ∧ Relation.ReflTransGen (fun u v => u ≠ z ∧ v ≠ z ∧ R u v) a c := by
  induction h with
  | refl =>
    by_cases hz : z = a
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨Ne.symm hz, .refl⟩)
  | @tail u v _ huv ih =>
    rcases ih with ih | ⟨hu, hp⟩ | ih
    · exact Or.inl ih
    · by_cases hv : v = z
      · exact Or.inr (Or.inr ⟨u, hu, hv ▸ huv, hp⟩)
      · exact Or.inr (Or.inl ⟨hv, hp.tail ⟨hu, hv, huv⟩⟩)
    · exact Or.inr (Or.inr ih)

variable [Fintype X] [Fintype C] [DecidableEq X] {r : X} {p : Bool}
variable (h : IsCircleSystem endp tgt)
include h

/-- In an in-tree within the bound the crossings that turn against the preference leave different
circles. -/
theorem eq_of_endp_eq_of_card_le {ψ : {v // v ≠ r} → Bool} (hψ : IsInTree tgt r ψ)
    (hle : (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card)
    {u u' : {v // v ≠ r}} (hu : ψ u = !p) (hu' : ψ u' = !p) (he : endp u p = endp u' p) :
    u = u' := by
  classical
  set F := Finset.univ.filter fun u => ψ u = !p with hF
  have hsub : sideCircles endp r p ⊆ F.image fun u : {v // v ≠ r} => endp (u : X) p := by
    intro L hL
    obtain ⟨v, hv, hv'⟩ :=
      exists_exit h hψ (Finset.mem_filter.1 hL).2.1 (Finset.mem_filter.1 hL).2.2
    exact Finset.mem_image.2 ⟨v, by simpa [hF] using hv', hv⟩
  have hcard : (F.image fun u : {v // v ≠ r} => endp (u : X) p).card = F.card :=
    le_antisymm Finset.card_image_le (hle.trans (Finset.card_le_card hsub))
  exact Finset.injOn_of_card_image_eq hcard (by simpa [hF] using hu) (by simpa [hF] using hu') he

/-- A circle met by `T` that still has a crossing outside `T`. -/
def IsOpenCircle (endp : X → Bool → C) (T : Finset X) (M : C) : Prop :=
  (∃ w ∈ T, ∃ c, endp w c = M) ∧ ∃ v ∉ T, ∃ c, endp v c = M

/-- No crossing off the circle `L` can be attached to `T` at its end `p`, nor at its end `!p` with
a new circle at its end `p`. -/
def IsStuck (endp : X → Bool → C) (tgt : Bool → X → X) (p : Bool) (T : Finset X) (L : C) : Prop :=
  ∀ v ∉ T, ∀ q, tgt q v ∈ T → (∀ c, endp v c ≠ L) → q ≠ p ∧ ∃ w ∈ T, ∃ c, endp w c = endp v p

variable {T : Finset X} {φ : {v // v ≠ r} → Bool} {L : C}

/-- From an open circle of a stuck partial tree a crossing to its end `p` leads to `L` or to
another open circle. -/
theorem IsStuck.exists_step (hstk : IsStuck endp tgt p T L)
    (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ)
    (hL : ∀ w ∈ T, ∀ c, endp w c ≠ L) (hon : OnSide endp r L p) {M : C}
    (hM : IsOpenCircle endp T M) :
    ∃ a ∉ T, endp a (!p) = M ∧ tgt (!p) a ∈ T ∧
      (endp a p = L ∨ IsOpenCircle endp T (endp a p)) := by
  classical
  have hnot : ¬ OnSide endp r L (!p) := fun hh => by
    cases p
    · exact h.not_onSide_and_onSide r L ⟨hon, hh⟩
    · exact h.not_onSide_and_onSide r L ⟨hh, hon⟩
  obtain ⟨⟨w, hw, c, hwc⟩, u, hu, b, hub⟩ := hM
  obtain ⟨a, ha, d, had, hd⟩ := exists_boundary h hu hw hub hwc
  have hML : M ≠ L := hwc ▸ hL w hw c
  rcases Bool.eq_or_eq_not d p with rfl | rfl
  · exfalso
    by_cases hall : ∀ c, endp a c ≠ L
    · exact (hstk a ha d hd hall).1 rfl
    · push Not at hall
      obtain ⟨e, he⟩ := hall
      have hed : e = !d := Bool.eq_not_iff.2 fun e' => hML (had.symm.trans (e' ▸ he))
      refine hnot ⟨a, hed ▸ he, ?_⟩
      rw [Bool.not_not, had, ← hwc]
      exact hP.adjAvoiding h hL hw c
  · refine ⟨a, ha, had, hd, ?_⟩
    by_cases ht : ∃ w ∈ T, ∃ c, endp w c = endp a p
    · exact Or.inr ⟨ht, a, ha, p, rfl⟩
    · refine Or.inl ?_
      by_contra hneL
      have hall : ∀ c, endp a c ≠ L := fun c => by
        rcases Bool.eq_or_eq_not c p with rfl | rfl
        · exact hneL
        · exact had ▸ hML
      obtain ⟨w', hw', c', hc'⟩ := (hstk a ha (!p) hd hall).2
      exact ht ⟨w', hw', c', hc'⟩

/-- From an open circle of a stuck partial tree a chain ends at `L`, at a crossing that may open
`L`. -/
theorem IsStuck.exists_chain (hstk : IsStuck endp tgt p T L)
    (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ)
    (hL : ∀ w ∈ T, ∀ c, endp w c ≠ L) (hon : OnSide endp r L p) {M : C}
    (hM : IsOpenCircle endp T M) :
    Relation.ReflTransGen (ChainStep endp p) M L ∧ ∃ v ∉ T, tgt (!p) v ∈ T ∧ endp v p = L := by
  have hwf : WellFounded fun a b => Relation.TransGen (ChainStep endp p) b a :=
    @Finite.wellFounded_of_trans_of_irrefl C _ _ ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
      ⟨fun a => not_transGen_chainStep h p a⟩
  induction M using hwf.induction with
  | _ M ihM =>
    obtain ⟨a, ha, had, hd, hl | hS⟩ := hstk.exists_step h hP hL hon hM
    · exact ⟨.single ⟨a, had, hl⟩, a, ha, hd, hl⟩
    · obtain ⟨h1, h2⟩ := ihM _ (.single ⟨a, had, rfl⟩) hS
      exact ⟨h1.head ⟨a, had, rfl⟩, h2⟩

/-- When the far end of a crossing on the side `p` of `L` is met by a stuck partial tree, a
crossing to the same far end may open `L`. -/
theorem IsStuck.exists_opening (hstk : IsStuck endp tgt p T L)
    (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ)
    (hL : ∀ w ∈ T, ∀ c, endp w c ≠ L) (hon : OnSide endp r L p) {x : X} (hx : endp x p = L)
    (ht : ∃ w ∈ T, ∃ c, endp w c = endp x (!p)) :
    ∃ a, a ∉ T ∧ endp a (!p) = endp x (!p) ∧ tgt (!p) a ∈ T ∧ endp a p = L := by
  have hxT : x ∉ T := fun hh => hL x hh p hx
  obtain ⟨a, ha, had, hd, hl | hS⟩ := hstk.exists_step h hP hL hon ⟨ht, x, hxT, !p, rfl⟩
  · exact ⟨a, ha, had, hd, hl⟩
  · exfalso
    obtain ⟨hg, -⟩ := hstk.exists_chain h hP hL hon hS
    obtain ⟨⟨w', hw', c', hc'⟩, -⟩ := hS
    have hgL : endp a p ≠ L := hc' ▸ hL w' hw' c'
    obtain hEq | ⟨c, ⟨b, hb, hb'⟩, hc⟩ := hg.cases_head
    · exact hgL hEq
    have h1 := (adjAvoiding_of_chain h ⟨b, hb, hb'⟩ hc).tail
      (⟨hgL.symm, had ▸ h.endp_not_ne a p, x, p, hx, rfl⟩ :
        AdjAvoiding endp (endp a p) L (endp x (!p)))
    rw [← had, ← hb'] at h1
    cases p
    · exact h.cut _ b a hb rfl h1
    · exact h.cut _ a b rfl hb (adjAvoiding_symm h1)

/-- When that far end is not met yet and is joined to the root away from `L`, the tree grows and
another circle takes the place of `L`. -/
theorem IsStuck.exists_next (hstk : IsStuck endp tgt p T L)
    (hP : IsPartialTree (endp := endp) (tgt := tgt) r p T φ)
    (hL : ∀ w ∈ T, ∀ c, endp w c ≠ L) {x : X} (hx : endp x p = L)
    (hxr : Relation.ReflTransGen (AdjAvoiding endp L) (endp x (!p)) (endp r false))
    (hfar : ∀ w ∈ T, ∀ c, endp w c ≠ endp x (!p)) :
    ∃ (v : X) (φ' : {v // v ≠ r} → Bool) (M : C) (w x' : X), v ∉ T ∧
      IsPartialTree (endp := endp) (tgt := tgt) r p (Insert.insert v T) φ' ∧
      (∀ u ∈ Insert.insert v T, ∀ c, endp u c ≠ M) ∧ endp w p = M ∧ endp x' p = M ∧
      endp w (!p) ≠ endp x' (!p) ∧
      Relation.ReflTransGen (AdjAvoiding endp M) (endp w (!p)) (endp r false) ∧
      Relation.ReflTransGen (AdjAvoiding endp M) (endp x' (!p)) (endp r false) := by
  classical
  let U : C → C → Prop := fun a b => CircleAdj endp a b ∧
    ((∀ w ∈ T, ∀ c, endp w c ≠ a) ∧ a ≠ L) ∧ (∀ w ∈ T, ∀ c, endp w c ≠ b) ∧ b ≠ L
  -- the first circle met on the way to the root
  obtain ⟨M, N, hM, hML, ⟨w₀, hw₀, c₀, hN⟩, hMN, hU⟩ : ∃ M N,
      (∀ w ∈ T, ∀ c, endp w c ≠ M) ∧ M ≠ L ∧ (∃ w ∈ T, ∃ c, endp w c = N) ∧
      CircleAdj endp M N ∧ Relation.ReflTransGen U (endp x (!p)) M := by
    have hxL : endp x (!p) ≠ L := fun e => h.endp_not_ne x p (e.trans hx.symm)
    generalize endp x (!p) = z at hxr hfar hxL ⊢
    induction hxr using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl (hfar r hP.root_mem false)
    | @head z z' hzz _ ihz =>
      by_cases ht : ∃ w ∈ T, ∃ c, endp w c = z'
      · exact ⟨z, z', hfar, hxL, ht, hzz.2.2, .refl⟩
      · push Not at ht
        obtain ⟨M, N, h1, h2, h3, h4, h5⟩ := ihz ht hzz.2.1
        exact ⟨M, N, h1, h2, h3, h4, h5.head ⟨hzz.2.2, ⟨hfar, hxL⟩, ht, hzz.2.1⟩⟩
  obtain ⟨w, c, hwM, hwN⟩ := hMN
  have hwT : w ∉ T := fun hh => hM w hh c hwM
  have hNS : IsOpenCircle endp T N := ⟨⟨w₀, hw₀, c₀, hN⟩, w, hwT, !c, hwN⟩
  have hNL : N ≠ L := hN ▸ hL w₀ hw₀ c₀
  obtain ⟨hNc, v, hvT, hvt, hvL⟩ := hstk.exists_chain h hP hL ⟨x, hx, hxr⟩ hNS
  -- the crossing to the circle met is on its side `!p`
  have hcp : c = p := by
    by_contra hne'
    obtain hEq | ⟨g, ⟨a, ha, ha'⟩, hg⟩ := hNc.cases_head
    · exact hNL hEq
    have hNU : ∀ y, (∀ w ∈ T, ∀ c, endp w c ≠ y) → y ≠ N := fun y hy e =>
      hy w₀ hw₀ c₀ (hN.trans e.symm)
    have h1 : Relation.ReflTransGen (AdjAvoiding endp N) g M :=
      ((adjAvoiding_of_chain h ⟨a, ha, ha'⟩ hg).tail
        (⟨hNL.symm, hNU _ hfar, x, p, hx, rfl⟩ : AdjAvoiding endp N L (endp x (!p)))).trans
        (Relation.ReflTransGen.mono (fun a b hab => ⟨hNU _ hab.2.1.1, hNU _ hab.2.2.1, hab.1⟩)
          _ _ hU)
    have hc' : c = !p := Bool.eq_not_iff.2 hne'
    subst hc'
    rw [Bool.not_not] at hwN
    rw [← ha', ← hwM] at h1
    cases p
    · exact h.cut N a w ha hwN h1
    · exact h.cut N w a hwN ha (adjAvoiding_symm h1)
  subst hcp
  -- the circle met and a second circle, both joined to the root away from `M`
  obtain ⟨v', hv'T, hv'⟩ : ∃ v', tgt (!c) v = v' ∧ v' ∈ T := ⟨_, rfl, hvt⟩
  obtain ⟨c₁, hc₁⟩ := h.tgt_mem v (!c)
  rw [hv'T] at hc₁
  have hLr : Relation.ReflTransGen (AdjAvoiding endp M) L (endp r false) :=
    Relation.ReflTransGen.head ⟨hML.symm, hc₁ ▸ hM v' hv' c₁, v, c, hvL, rfl⟩
      (hc₁ ▸ hP.adjAvoiding h hM hv' c₁)
  obtain ⟨K, hK, hKN, hKr⟩ : ∃ K, CircleAdj endp M K ∧ K ≠ N ∧
      Relation.ReflTransGen (AdjAvoiding endp M) K (endp r false) := by
    rcases exists_last_step hU M with h1 | ⟨h1, -⟩ | ⟨K, hKM, hK, hpath⟩
    · exact ⟨L, ⟨x, !c, h1.symm, by rw [Bool.not_not]; exact hx⟩, hNL.symm, hLr⟩
    · exact absurd rfl h1
    · obtain ⟨⟨z, e, hz, hz'⟩, ⟨hKT, hKL⟩, -⟩ := hK
      refine ⟨K, ⟨z, !e, hz', by rwa [Bool.not_not]⟩, fun e' =>
        hKT w₀ hw₀ c₀ (hN.trans e'.symm), ?_⟩
      have hxM : endp x (!c) ≠ M := by
        rcases hpath.cases_head with h2 | ⟨_, h2, -⟩
        · exact h2 ▸ hKM
        · exact h2.1
      have h2 : Relation.ReflTransGen (AdjAvoiding endp M) K (endp x (!c)) :=
        adjAvoiding_symm (Relation.ReflTransGen.mono
          (fun a b hab => ⟨hab.1, hab.2.1, hab.2.2.1⟩) _ _ hpath)
      exact (h2.tail ⟨hxM, hML.symm, x, !c, rfl, by rw [Bool.not_not]; exact hx⟩).trans hLr
  obtain ⟨x', e, hx'M, hx'K⟩ := hK
  have hwr : Relation.ReflTransGen (AdjAvoiding endp M) (endp w (!c)) (endp r false) :=
    hwN ▸ hN ▸ hP.adjAvoiding h hM hw₀ c₀
  have hec : e = c := by
    by_contra hne'
    have h1 : OnSide endp r M c := ⟨w, hwM, hwr⟩
    have h2 : OnSide endp r M e := ⟨x', hx'M, hx'K ▸ hKr⟩
    rw [Bool.eq_not_iff.2 hne'] at h2
    cases c
    · exact h.not_onSide_and_onSide r M ⟨h1, h2⟩
    · exact h.not_onSide_and_onSide r M ⟨h2, h1⟩
  subst hec
  have hvr : v ≠ r := fun e' => hvT (e' ▸ hP.root_mem)
  refine ⟨v, _, M, w, x', hvT, hP.attach h hvT hvr hvt (Or.inr (hvL ▸ hL)), fun u hu => ?_,
    hwM, hx'M, by rw [hwN, hx'K]; exact hKN.symm, hwr, hx'K ▸ hKr⟩
  rcases Finset.mem_insert.1 hu with rfl | hu
  · intro d
    rcases Bool.eq_or_eq_not d e with rfl | rfl
    · exact hvL ▸ hML.symm
    · exact hc₁ ▸ hM v' hv' c₁
  · exact hM u hu

/-- **Two extreme in-trees.**  A partial tree off the circle `L`, two crossings of whose side `p`
have different far ends joined to the root away from `L`, grows into two different in-trees
within the bound. -/
theorem exists_two_inTrees :
    ∀ (n : ℕ) (T : Finset X) (φ : {v // v ≠ r} → Bool) (L : C) (x₁ x₂ : X), Tᶜ.card ≤ n →
      IsPartialTree (endp := endp) (tgt := tgt) r p T φ → (∀ w ∈ T, ∀ c, endp w c ≠ L) →
      endp x₁ p = L → endp x₂ p = L → endp x₁ (!p) ≠ endp x₂ (!p) →
      Relation.ReflTransGen (AdjAvoiding endp L) (endp x₁ (!p)) (endp r false) →
      Relation.ReflTransGen (AdjAvoiding endp L) (endp x₂ (!p)) (endp r false) →
      ∃ ψ ψ' : {v // v ≠ r} → Bool, ψ ≠ ψ' ∧ IsInTree tgt r ψ ∧ IsInTree tgt r ψ' ∧
        (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card ∧
        (Finset.univ.filter fun u => ψ' u = !p).card ≤ (sideCircles endp r p).card := by
  classical
  intro n
  induction n with
  | zero =>
    intro T φ L x₁ _ hn _ hL hx₁ _ _ _ _
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hn
    exact absurd hx₁ (hL x₁ (by simp [hn]) p)
  | succ n ih =>
    intro T φ L x₁ x₂ hn hP hL hx₁ hx₂ hne hr₁ hr₂
    have hsmall : ∀ v ∉ T, (Insert.insert v T)ᶜ.card ≤ n := fun v hv => by
      rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hv)]
      omega
    by_cases hgrow : ∃ v ∉ T, ∃ q, tgt q v ∈ T ∧ (∀ c, endp v c ≠ L) ∧
        (q = p ∨ ∀ w ∈ T, ∀ c, endp w c ≠ endp v p)
    · obtain ⟨v, hv, q, hq, hvL, hfresh⟩ := hgrow
      have hvr : v ≠ r := fun e => hv (e ▸ hP.root_mem)
      refine ih _ _ L x₁ x₂ (hsmall v hv) (hP.attach h hv hvr hq hfresh) (fun w hw => ?_)
        hx₁ hx₂ hne hr₁ hr₂
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hvL
      · exact hL w hw
    push Not at hgrow
    have hstk : IsStuck endp tgt p T L := hgrow
    have hrec : ∀ x, endp x p = L →
        Relation.ReflTransGen (AdjAvoiding endp L) (endp x (!p)) (endp r false) →
        (∀ w ∈ T, ∀ c, endp w c ≠ endp x (!p)) →
        ∃ ψ ψ' : {v // v ≠ r} → Bool, ψ ≠ ψ' ∧ IsInTree tgt r ψ ∧ IsInTree tgt r ψ' ∧
          (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card ∧
          (Finset.univ.filter fun u => ψ' u = !p).card ≤ (sideCircles endp r p).card :=
      fun x hx hxr hfar => by
        obtain ⟨v, φ', M, w, x', hv, hP', hM, hw, hx', hne', hr, hr'⟩ :=
          hstk.exists_next h hP hL hx hxr hfar
        exact ih _ φ' M w x' (hsmall v hv) hP' hM hw hx' hne' hr hr'
    by_cases ht₁ : ∃ w ∈ T, ∃ c, endp w c = endp x₁ (!p)
    swap
    · push Not at ht₁
      exact hrec x₁ hx₁ hr₁ ht₁
    by_cases ht₂ : ∃ w ∈ T, ∃ c, endp w c = endp x₂ (!p)
    swap
    · push Not at ht₂
      exact hrec x₂ hx₂ hr₂ ht₂
    -- two crossings may open `L`
    obtain ⟨a₁, ha₁, hf₁, ht₁', hl₁⟩ := hstk.exists_opening h hP hL ⟨x₁, hx₁, hr₁⟩ hx₁ ht₁
    obtain ⟨a₂, ha₂, hf₂, ht₂', hl₂⟩ := hstk.exists_opening h hP hL ⟨x₂, hx₂, hr₂⟩ hx₂ ht₂
    have htree : ∀ a, a ∉ T → tgt (!p) a ∈ T → endp a p = L → ∃ (ψ : {v // v ≠ r} → Bool)
        (har : a ≠ r), IsInTree tgt r ψ ∧ ψ ⟨a, har⟩ = !p ∧
          (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card := by
      intro a ha hta hla
      have har : a ≠ r := fun e => ha (e ▸ hP.root_mem)
      obtain ⟨ψ, h1, h2, h3⟩ :=
        (hP.attach h ha har hta (Or.inr (hla ▸ hL))).exists_extend h
      exact ⟨ψ, har, h1, by rw [h2 _ (Finset.mem_insert_self a T), Function.update_self], h3⟩
    obtain ⟨ψ, har₁, hψ, hψa, hψle⟩ := htree a₁ ha₁ ht₁' hl₁
    obtain ⟨ψ', har₂, hψ', hψa', hψle'⟩ := htree a₂ ha₂ ht₂' hl₂
    refine ⟨ψ, ψ', fun e => hne ?_, hψ, hψ', hψle, hψle'⟩
    subst e
    rw [← hf₁, ← hf₂, show a₁ = a₂ from congrArg Subtype.val
      (eq_of_endp_eq_of_card_le h hψ hψle hψa hψa' (hl₁.trans hl₂.symm))]

/-- **One far end on each side.**  If at every root and for both kinds only one in-tree is within
the bound, two crossings of one circle whose far ends are joined away from it have the same far
end. -/
theorem eq_of_unique (huniq : ∀ (r : X) (p : Bool) (ψ ψ' : {v // v ≠ r} → Bool),
      IsInTree tgt r ψ → IsInTree tgt r ψ' →
      (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card →
      (Finset.univ.filter fun u => ψ' u = !p).card ≤ (sideCircles endp r p).card → ψ = ψ')
    {L : C} {x y : X} {b c : Bool} (hx : endp x b = L) (hy : endp y c = L)
    (hjoin : Relation.ReflTransGen (AdjAvoiding endp L) (endp x (!b)) (endp y (!c))) :
    endp x (!b) = endp y (!c) := by
  classical
  by_contra hne
  obtain hEq | ⟨z, hz, -⟩ := hjoin.cases_head
  · exact hne hEq
  -- the root joins the first far end to its neighbour
  obtain ⟨hxL, hzL, r, e, he, he'⟩ := hz
  have hrL : ∀ d, endp r d ≠ L := fun d => by
    rcases Bool.eq_or_eq_not d e with rfl | rfl
    · exact he ▸ hxL
    · exact he' ▸ hzL
  have hr₁ : Relation.ReflTransGen (AdjAvoiding endp L) (endp x (!b)) (endp r false) :=
    he ▸ reflTransGen_ends hrL e false
  have hr₂ := (adjAvoiding_symm hjoin).trans hr₁
  have hbc : c = b := by
    by_contra hcb
    have h1 : OnSide endp r L b := ⟨x, hx, hr₁⟩
    have h2 : OnSide endp r L c := ⟨y, hy, hr₂⟩
    rw [Bool.eq_not_iff.2 hcb] at h2
    cases b
    · exact h.not_onSide_and_onSide r L ⟨h1, h2⟩
    · exact h.not_onSide_and_onSide r L ⟨h2, h1⟩
  subst hbc
  obtain ⟨ψ, ψ', hψne, h1, h2, h3, h4⟩ := exists_two_inTrees h _ {r} _ L x y le_rfl
    (isPartialTree_singleton r c)
    (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hrL) hx hy hne hr₁ hr₂
  exact hψne (huniq r c ψ ψ' h1 h2 h3 h4)

/-- **The circles form a tree.**  If at every root and for both kinds only one in-tree is within
the bound, the graph of the circles with parallel crossings merged is a tree. -/
theorem isTree_of_unique [Nonempty X] (huniq : ∀ (r : X) (p : Bool)
      (ψ ψ' : {v // v ≠ r} → Bool), IsInTree tgt r ψ → IsInTree tgt r ψ' →
      (Finset.univ.filter fun u => ψ u = !p).card ≤ (sideCircles endp r p).card →
      (Finset.univ.filter fun u => ψ' u = !p).card ≤ (sideCircles endp r p).card → ψ = ψ') :
    (SimpleGraph.fromRel (CircleAdj endp)).IsTree := by
  classical
  set G := SimpleGraph.fromRel (CircleAdj endp) with hG
  have hadj : ∀ {a b}, G.Adj a b → CircleAdj endp a b := fun {a b} hab => by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h' | ⟨x, c, h1, h2⟩
    · exact h'
    · exact ⟨x, !c, h2, by rwa [Bool.not_not]⟩
  refine ⟨?_, ?_⟩
  · have hne : Nonempty C := ⟨endp (Classical.arbitrary X) false⟩
    refine ⟨fun a b => ?_⟩
    induction h.conn a b with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail y z _ hyz ih =>
      refine ih.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl hyz⟩))
      obtain ⟨v, c, hv, hv'⟩ := hyz
      rw [← hv, ← hv']
      exact (h.endp_not_ne v c).symm
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro L B hLB
    rw [SimpleGraph.isBridge_iff]
    rintro hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    cases q with
    | nil => exact hLB.ne rfl
    | @cons _ A _ hLA q' =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      obtain ⟨hLA', hAB⟩ : G.Adj L A ∧ A ≠ B := by
        rw [SimpleGraph.deleteEdges_adj] at hLA
        exact ⟨hLA.1, fun e => hLA.2 (by simp [e])⟩
      obtain ⟨x, b, hx, hx'⟩ := hadj hLA'
      obtain ⟨y, c, hy, hy'⟩ := hadj hLB
      have hpath : ∀ {a a'} (w : (G.deleteEdges {s(L, B)}).Walk a a'), L ∉ w.support →
          Relation.ReflTransGen (AdjAvoiding endp L) a a' := by
        intro a a' w
        induction w with
        | nil => exact fun _ => .refl
        | @cons u v _ huv w ihw =>
          intro hw
          rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hw
          rw [SimpleGraph.deleteEdges_adj] at huv
          exact (ihw hw.2).head ⟨Ne.symm hw.1,
            fun e => hw.2 (by subst e; exact w.start_mem_support), hadj huv.1⟩
      exact hAB (hx' ▸ hy' ▸ eq_of_unique h huniq hx hy (hx'.symm ▸ hy'.symm ▸ hpath q' hq.2))

/-- **Unit extreme coefficients give a tree.**  If, for every root, the lowest and the highest
coefficient of the tree polynomial are units, the graph of the circles with parallel crossings
merged is a tree. -/
theorem isTree_of_isUnit_coeff [Nonempty X] (hunit : ∀ (r : X) (k : ℤ),
      let P : LaurentPolynomial ℤ :=
        ((laplacian tgt (fun c => if c then -LaurentPolynomial.T 1 else 1)).submatrix
          (Subtype.val : {v // v ≠ r} → X) Subtype.val).det
      P.coeff k ≠ 0 → (∀ j < k, P.coeff j = 0) ∨ (∀ j, k < j → P.coeff j = 0) →
        IsUnit (P.coeff k)) :
    (SimpleGraph.fromRel (CircleAdj endp)).IsTree := by
  classical
  refine isTree_of_unique h fun r p ψ ψ' hψ hψ' hle hle' => ?_
  set P : LaurentPolynomial ℤ :=
    ((laplacian tgt (fun c => if c then -LaurentPolynomial.T 1 else 1)).submatrix
      (Subtype.val : {v // v ≠ r} → X) Subtype.val).det
  have hcoeff : ∀ m : ℕ, P.coeff (m : ℤ) = (-1) ^ m * ((Finset.univ.filter
      fun χ : {v // v ≠ r} → Bool => IsInTree tgt r χ ∧ weightDegree χ = m).card : ℤ) :=
    coeff_det_submatrix_laplacian (tgt := tgt) (r := r)
  obtain ⟨a, d, -, ha, had, hout, -⟩ := exists_coeff_det_of_isCircleSystem h r
  have hfalse : ∀ χ : {v // v ≠ r} → Bool,
      (Finset.univ.filter fun u => χ u = !false).card = weightDegree χ := fun _ => rfl
  have htrue : ∀ χ : {v // v ≠ r} → Bool, weightDegree χ +
      (Finset.univ.filter fun u => χ u = !true).card = Fintype.card {v // v ≠ r} := fun χ => by
    rw [← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => χ u = true)]
    refine congrArg₂ (· + ·) rfl (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))
    simp
  -- a tree within the bound has the extreme degree
  have hext : ∀ χ, IsInTree tgt r χ →
      (Finset.univ.filter fun u => χ u = !p).card ≤ (sideCircles endp r p).card →
      (weightDegree χ : ℤ) = if p then ((a + d : ℕ) : ℤ) else a := by
    intro χ hχ hχle
    have hin : ∀ m : ℕ, P.coeff (m : ℤ) ≠ 0 → (a : ℤ) ≤ m ∧ (m : ℤ) ≤ a + d := fun m hm => by
      by_contra hc
      exact hm (hout m (by omega))
    have hχne : P.coeff (weightDegree χ : ℤ) ≠ 0 := by
      rw [hcoeff]
      refine mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨χ, ?_⟩))
      simp [hχ]
    obtain ⟨h1, h2⟩ := hin _ hχne
    -- a tree of the extreme degree
    have hex : ∀ m : ℕ, P.coeff (m : ℤ) ≠ 0 → ∃ χ', IsInTree tgt r χ' ∧ weightDegree χ' = m :=
      fun m hm => by
        rw [hcoeff, mul_ne_zero_iff, Nat.cast_ne_zero, Finset.card_ne_zero] at hm
        obtain ⟨χ', hχ'⟩ := hm.2
        exact ⟨χ', (Finset.mem_filter.1 hχ').2⟩
    cases p
    · obtain ⟨χ₀, hχ₀, e⟩ := hex a ha
      have h3 := hfalse χ₀ ▸ card_sideCircles_le h hχ₀ false
      rw [hfalse] at hχle
      simp only [Bool.false_eq_true, if_false]
      omega
    · obtain ⟨χ₀, hχ₀, e⟩ := hex (a + d) (by push_cast; exact had)
      have h3 := card_sideCircles_le h hχ₀ true
      have h4 := htrue χ₀
      have h5 := htrue χ
      simp only [if_true]
      omega
  obtain ⟨m, hm, hm', hu⟩ : ∃ m : ℕ, weightDegree ψ = m ∧ weightDegree ψ' = m ∧
      IsUnit (P.coeff (m : ℤ)) := by
    have h1 := hext ψ hψ hle
    have h2 := hext ψ' hψ' hle'
    refine ⟨_, rfl, by omega, hunit r _ ?_ ?_⟩
    · rw [h1]
      cases p
      · exact ha
      · rw [if_pos rfl, Nat.cast_add]
        exact had
    · rw [h1]
      cases p
      · exact Or.inl fun j hj => hout j (Or.inl hj)
      · exact Or.inr fun j hj => hout j (Or.inr (by simpa using hj))
  rw [hcoeff] at hu
  have hone := Int.isUnit_iff_natAbs_eq.1 (isUnit_of_mul_isUnit_right hu)
  rw [Int.natAbs_natCast] at hone
  exact Finset.card_le_one.1 hone.le ψ (by simp [hψ, hm]) ψ' (by simp [hψ', hm'])

end OutTree
