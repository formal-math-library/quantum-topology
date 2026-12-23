/-
The value of a cut of a graph does not depend on the cut.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutExchange
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutValues
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledLeaves
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormSigns

/-!
# Values of cuts do not depend on the cut

Two cuts of a graph to trees are joined by exchanges: an edge that only the second cuts is cut
instead of an edge that only the first cuts and that leads across it.  Linear maps of places which
depend only on the places of the legs and vanish on exchanges across a clasped pair give the
same value to both.

## Main definitions

* `CutTree.cutSlots`: the half-edges at which a cut cuts.

## Main results

* `CylinderLie.cutValue_eq`: two values of cuts of a graph agree.
-/

noncomputable section

namespace FiniteTypeFoundations.CutTree

open Jacobi Jacobi.Diagram

variable {V L C : Type} [Fintype V] {G : Diagram V L} {D : Diagram V (L ⊕ C × Bool)}

open Classical in
/-- The half-edges at the vertices at which a cut cuts. -/
def cutSlots (D : Diagram V (L ⊕ C × Bool)) : Finset (V × Fin 3) :=
  Finset.univ.filter fun s => ∃ cb, D.pair (Sum.inl s) = Sum.inr (Sum.inr cb)

theorem mem_cutSlots {s : V × Fin 3} :
    s ∈ cutSlots D ↔ ∃ cb, D.pair (Sum.inl s) = Sum.inr (Sum.inr cb) := by
  classical
  simp [cutSlots]

omit [Fintype V] in
/-- The two halves of a cut edge. -/
theorem pair_of_cut (hG : IsCut G D) {c : C} {b : Bool} {s t : V × Fin 3}
    (hs : D.pair (Sum.inr (Sum.inr (c, b))) = Sum.inl s)
    (ht : D.pair (Sum.inr (Sum.inr (c, !b))) = Sum.inl t) :
    G.pair (Sum.inl s) = Sum.inl t := by
  have h := hG (Sum.inl s)
  rw [show keep (C × Bool) (Sum.inl s : HalfEdge V L) = Sum.inl s from rfl,
    show D.pair (Sum.inl s) = Sum.inr (Sum.inr (c, b)) by rw [← hs, D.pair_pair],
    show glued D (Sum.inr (Sum.inr (c, b))) = D.pair (Sum.inr (Sum.inr (c, !b))) from rfl,
    ht] at h
  rcases hg : G.pair (Sum.inl s) with v | l <;> simp [hg, keep] at h ⊢
  exact h

omit [Fintype V] in
/-- An edge that is not cut is that of the graph. -/
theorem pair_keep_of_forall_ne (hG : IsCut G D) {x : HalfEdge V L}
    (hx : ∀ cb, D.pair (keep (C × Bool) x) ≠ Sum.inr (Sum.inr cb)) :
    D.pair (keep (C × Bool) x) = keep (C × Bool) (G.pair x) := by
  rw [hG x]
  rcases h : D.pair (keep (C × Bool) x) with s | l | cb
  · rfl
  · rfl
  · exact absurd h (hx cb)

variable [Nonempty V]

/-- The other half of a cut edge is cut. -/
theorem exists_of_mem_cutSlots (hc : D.Connected) (hG : IsCut G D) {s : V × Fin 3}
    (hs : s ∈ cutSlots D) : ∃ c b t, D.pair (Sum.inr (Sum.inr (c, b))) = Sum.inl s ∧
      D.pair (Sum.inr (Sum.inr (c, !b))) = Sum.inl t ∧ G.pair (Sum.inl s) = Sum.inl t ∧
        t ∈ cutSlots D := by
  obtain ⟨⟨c, b⟩, h⟩ := mem_cutSlots.mp hs
  have hs' : D.pair (Sum.inr (Sum.inr (c, b))) = Sum.inl s := by rw [← h, D.pair_pair]
  obtain ⟨t, ht⟩ := exists_pair_leg_eq_inl hc (Sum.inr (c, !b))
  exact ⟨c, b, t, hs', ht, pair_of_cut hG hs' ht,
    mem_cutSlots.mpr ⟨(c, !b), by rw [← ht, D.pair_pair]⟩⟩

/-- Each cut edge is cut at two half-edges. -/
theorem card_cutSlots [Fintype C] (hc : D.Connected) :
    (cutSlots D).card = Fintype.card (C × Bool) := by
  choose q hq using exists_pair_leg_eq_inl hc
  have hinj : Function.Injective fun cb => q (Sum.inr cb) := fun a b h =>
    Sum.inr_injective (Sum.inr_injective (D.pair_injective
      ((hq (Sum.inr a)).trans ((congrArg Sum.inl h).trans (hq (Sum.inr b)).symm))))
  classical
  have : cutSlots D = Finset.univ.image fun cb => q (Sum.inr cb) := by
    ext s
    simp only [mem_cutSlots, Finset.mem_image, Finset.mem_univ, true_and]
    refine exists_congr fun cb => ⟨fun h => ?_, fun h => ?_⟩
    · exact Sum.inl_injective ((hq (Sum.inr cb)).symm.trans (by rw [← h, D.pair_pair]))
    · rw [← h, ← hq, D.pair_pair]
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Two cuts at the same edges differ by a bijection of their legs. -/
theorem exists_equiv_of_cutSlots_eq {C' : Type} {D' : Diagram V (L ⊕ C' × Bool)}
    (hc : D.Connected) (hc' : D'.Connected) (hG : IsCut G D) (hG' : IsCut G D')
    (h : cutSlots D = cutSlots D') :
    ∃ u : C × Bool ≃ C' × Bool, (∀ c b, u (c, !b) = ((u (c, b)).1, !(u (c, b)).2)) ∧
      D.map (isoEquiv (Equiv.refl V) (Equiv.sumCongr (Equiv.refl L) u)) = D' := by
  have hmem : ∀ cb : C × Bool, ∃ cb' s, D.pair (Sum.inr (Sum.inr cb)) = Sum.inl s ∧
      D'.pair (Sum.inr (Sum.inr cb')) = Sum.inl s := fun cb => by
    obtain ⟨s, hs⟩ := exists_pair_leg_eq_inl hc (Sum.inr cb)
    obtain ⟨cb', h'⟩ := mem_cutSlots.mp
      (h ▸ mem_cutSlots.mpr ⟨cb, by rw [← hs, D.pair_pair]⟩ : s ∈ cutSlots D')
    exact ⟨cb', s, hs, by rw [← h', D'.pair_pair]⟩
  choose u su hu hu' using hmem
  have hinj : Function.Injective u := fun a b e => by
    have hs : su a = su b := Sum.inl_injective ((hu' a).symm.trans (e ▸ hu' b))
    exact Sum.inr_injective (Sum.inr_injective (D.pair_injective
      ((hu a).trans (hs ▸ (hu b).symm))))
  have hsurj : Function.Surjective u := fun cb' => by
    obtain ⟨s, hs⟩ := exists_pair_leg_eq_inl hc' (Sum.inr cb')
    obtain ⟨cb, h'⟩ := mem_cutSlots.mp
      (h ▸ mem_cutSlots.mpr ⟨cb', by rw [← hs, D'.pair_pair]⟩ : s ∈ cutSlots D)
    have e : su cb = s := Sum.inl_injective ((hu cb).symm.trans (by rw [← h', D.pair_pair]))
    exact ⟨cb, Sum.inr_injective (Sum.inr_injective (D'.pair_injective
      ((hu' cb).trans (e ▸ hs.symm))))⟩
  refine ⟨Equiv.ofBijective u ⟨hinj, hsurj⟩, fun c b => ?_, ?_⟩
  · change u (c, !b) = ((u (c, b)).1, !(u (c, b)).2)
    obtain ⟨t, ht⟩ := exists_pair_leg_eq_inl hc' (Sum.inr ((u (c, b)).1, !(u (c, b)).2))
    refine Sum.inr_injective (Sum.inr_injective (D'.pair_injective ((hu' (c, !b)).trans ?_)))
    rw [ht]
    exact congrArg Sum.inl (Sum.inl_injective ((pair_of_cut hG (hu (c, b)) (hu (c, !b))).symm.trans
      (pair_of_cut hG' (c := (u (c, b)).1) (b := (u (c, b)).2) (hu' (c, b)) ht)))
  · ext x
    set i := isoEquiv (Equiv.refl V) (Equiv.sumCongr (Equiv.refl L) (Equiv.ofBijective u
      ⟨hinj, hsurj⟩))
    obtain ⟨y, rfl⟩ := i.surjective x
    rw [map_pair_apply]
    have hi : ∀ z : HalfEdge V L, i (keep (C × Bool) z) = keep (C' × Bool) z := by
      rintro (s | l) <;> rfl
    have hkeep : ∀ z : HalfEdge V L, i (D.pair (keep (C × Bool) z)) =
        D'.pair (i (keep (C × Bool) z)) := fun z => by
      by_cases hz : ∃ cb, D.pair (keep (C × Bool) z) = Sum.inr (Sum.inr cb)
      · obtain ⟨cb, hz⟩ := hz
        have e : keep (C × Bool) z = Sum.inl (su cb) := by rw [← hu cb, ← hz, D.pair_pair]
        rw [hz, e, show i (Sum.inr (Sum.inr cb)) = Sum.inr (Sum.inr (u cb)) from rfl,
          show i (Sum.inl (su cb)) = Sum.inl (su cb) from rfl, ← hu' cb, D'.pair_pair]
      · push Not at hz
        rw [pair_keep_of_forall_ne hG hz, hi, hi]
        refine (pair_keep_of_forall_ne hG' fun cb' h' => ?_).symm
        rcases z with s | l
        · obtain ⟨cb, hcb⟩ := mem_cutSlots.mp (h.symm ▸ mem_cutSlots.mpr ⟨cb', h'⟩)
          exact hz cb hcb
        · obtain ⟨s, hs⟩ := exists_pair_leg_eq_inl hc' (Sum.inl l)
          exact Sum.inl_ne_inr (hs.symm.trans h')
    rcases y with s | l | cb
    · exact hkeep (Sum.inl s)
    · exact hkeep (Sum.inr l)
    · rw [hu cb, show i (Sum.inr (Sum.inr cb)) = Sum.inr (Sum.inr (u cb)) from rfl, hu' cb]
      rfl

/-- An edge which only the first cuts leads across one which only the second cuts. -/
theorem exists_crossing {C' : Type} {D' : Diagram V (L ⊕ C' × Bool)} [Fintype L] [Fintype C]
    (hc : D.Connected) (hD : ¬ D.HasCycle) (hG : IsCut G D) (hc' : D'.Connected)
    (hG' : IsCut G D') {p q : V × Fin 3} (hp : p ∈ cutSlots D') (hq : q ∈ cutSlots D')
    (hpq : D.pair (Sum.inl p) = Sum.inl q) :
    ∃ c b s t, D.pair (Sum.inr (Sum.inr (c, b))) = Sum.inl s ∧
      D.pair (Sum.inr (Sum.inr (c, !b))) = Sum.inl t ∧ s ∉ cutSlots D' ∧ t ∉ cutSlots D' ∧
      LinkedOff D (Sum.inl p) (Sum.inl p.1) (Sum.inl s.1) ∧
      ¬ LinkedOff D (Sum.inl p) (Sum.inl p.1) (Sum.inl t.1) := by
  let A : V → Prop := fun v => LinkedOff D (Sum.inl p) (Sum.inl p.1) (Sum.inl v)
  choose att hatt using exists_pair_leg_eq_inl hc'
  let f : V ⊕ (L ⊕ C' × Bool) → V := Sum.elim id fun m => (att m).1
  suffices h : ∃ s t, D'.pair (Sum.inl s) = Sum.inl t ∧ A s.1 ∧ ¬ A t.1 by
    obtain ⟨s, t, hst, hs, ht⟩ := h
    have hsn : s ∉ cutSlots D' := fun h => by
      obtain ⟨cb, h⟩ := mem_cutSlots.mp h
      exact Sum.inl_ne_inr (hst.symm.trans h)
    have hts : D'.pair (Sum.inl t) = Sum.inl s := by rw [← hst, D'.pair_pair]
    have htn : t ∉ cutSlots D' := fun h => by
      obtain ⟨cb, h⟩ := mem_cutSlots.mp h
      exact Sum.inl_ne_inr (hts.symm.trans h)
    have hGst : G.pair (Sum.inl s) = Sum.inl t := by
      have h := pair_keep_of_forall_ne (x := Sum.inl s) hG' fun cb h =>
        hsn (mem_cutSlots.mpr ⟨cb, h⟩)
      rw [show keep (C' × Bool) (Sum.inl s : HalfEdge V L) = Sum.inl s from rfl, hst] at h
      rcases hg : G.pair (Sum.inl s) with v | l <;> simp [hg, keep] at h ⊢
      exact h.symm
    have hsK : s ∈ cutSlots D := by
      by_contra hsK
      have h := pair_keep_of_forall_ne (x := Sum.inl s) hG fun cb h =>
        hsK (mem_cutSlots.mpr ⟨cb, h⟩)
      rw [hGst] at h
      exact ht (hs.tail ⟨Sum.inl s, fun e => hsn (Sum.inl_injective e ▸ hp),
        fun e => hsn (Sum.inl_injective (e.trans hpq) ▸ hq), rfl,
        (congrArg vertexOf h).trans rfl⟩)
    obtain ⟨c, b, t', h₁, h₂, h₃, -⟩ := exists_of_mem_cutSlots hc hG hsK
    obtain rfl : t' = t := Sum.inl_injective (h₃.symm.trans hGst)
    exact ⟨c, b, s, t', h₁, h₂, hsn, htn, hs, ht⟩
  have hfar : ¬ A q.1 := fun h => not_linkedOff hc hD (Sum.inl p) (by
    rw [hpq]; exact LinkedOff.symm h)
  by_contra hno
  push Not at hno
  have key : ∀ u w, D'.Linked u w → A (f u) → A (f w) := fun u w h => by
    induction h with
    | refl => exact id
    | tail _ h ih =>
      obtain ⟨z, rfl, rfl⟩ := h
      refine fun hu => ?_
      have hz := ih hu
      rcases z with s | m
      · rcases hs : D'.pair (Sum.inl s) with t | m
        · exact hno s t hs hz
        · obtain e : att m = s :=
            Sum.inl_injective ((hatt m).symm.trans (by rw [← hs, D'.pair_pair]))
          simpa [f, vertexOf, e] using hz
      · simpa [hatt m, f, vertexOf] using hz
  exact hfar (key (Sum.inl p.1) (Sum.inl q.1) (hc'.2 _ _) Relation.ReflTransGen.refl)

end FiniteTypeFoundations.CutTree

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot CutTree

variable {g k : ℕ} [NeZero k] {L C : Type} [Fintype L] [Fintype C]

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] W)
  (hrestrict : RestrictsTrees φ k)

include hrestrict

omit [NeZero k] in
/-- Cuts at the same edges have the same value. -/
theorem value_map_legs {C' : Type} [Fintype C'] (col : L → Fin g ⊕ Fin g)
    {D : Diagram (Fin k) (L ⊕ C × Bool)} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (e : L ⊕ C × Bool ≃ Fin (k + 2)) (e' : L ⊕ C' × Bool ≃ Fin (k + 2))
    (u : C × Bool ≃ C' × Bool) (hu : ∀ c b, u (c, !b) = ((u (c, b)).1, !(u (c, b)).2))
    (l : L ⊕ C × Bool) :
    φ (cutPlaces LeafSite.colour (fun a => .pair a true) col e')
        (fromRoot (genFamily ℚ) (e' (Equiv.sumCongr (Equiv.refl L) u l))
          ((D.map (isoEquiv (Equiv.refl (Fin k)) (Equiv.sumCongr (Equiv.refl L) u))).word ℚ e'
            (Sum.inr (Equiv.sumCongr (Equiv.refl L) u l)))) =
      φ (cutPlaces LeafSite.colour (fun a => .pair a true) col e)
        (fromRoot (genFamily ℚ) (e l) (D.word ℚ e (Sum.inr l))) := by
  set U := Equiv.sumCongr (Equiv.refl L) u
  set π := e.symm.trans (U.trans e') with hπ
  set D₀ := D.map (isoEquiv (Equiv.refl (Fin k)) e)
  have hw : ∀ {M : Type} [Fintype M] (f : L ⊕ C × Bool ≃ M) (c : M → Fin (k + 2))
      (c' : L ⊕ C × Bool → Fin (k + 2)), (∀ m, c (f m) = c' m) →
      (D.map (isoEquiv (Equiv.refl (Fin k)) f)).word ℚ c (Sum.inr (f l)) =
        D.word ℚ c' (Sum.inr l) := fun {M} _ f c c' h => by
    rw [word, word, show Fintype.card (HalfEdge (Fin k) M) =
      Fintype.card (HalfEdge (Fin k) (L ⊕ C × Bool)) from
        (Fintype.card_congr (isoEquiv (Equiv.refl (Fin k)) f)).symm]
    exact lieWord_map_isoEquiv ℚ D (Equiv.refl (Fin k)) f c' c h _ (Sum.inr l)
  rw [hw U e' (e' ∘ U) fun _ => rfl, ← hw e π (e' ∘ U) (fun m => by simp [π]),
    show e' (U l) = π (e l) by simp [π],
    hrestrict _ (isFramePlaces_cutPlaces col e') π π.injective D₀ (hc.map_isoEquiv _ _)
      (fun h => hD ((hasCycle_map_isoEquiv_iff D _ _).mp h)) (e l),
    hw e id e fun _ => rfl]
  refine congrArg (fun P => φ P _) (funext fun a => ?_)
  obtain ⟨m, rfl⟩ := e.surjective a
  rcases m with m | ⟨c, b⟩
  · rcases hm : col m with i | i <;>
      simp [cutPlaces, π, U, hm, LeafSite.colour, LeafSite.restrict]
  · have h : π (e (Sum.inr (c, !b))) =
        e' (Sum.inr ((u (c, b)).1, !(u (c, b)).2)) := by simp [π, U, hu]
    simp only [cutPlaces, Equiv.symm_apply_apply]
    rw [show π (e (Sum.inr (c, b))) = e' (Sum.inr (u (c, b))) by simp [π, U]]
    simp only [Equiv.symm_apply_apply]
    rw [← h]
    exact restrict_pair_apply π.injective _ true

/-- **Two values of cuts of a graph agree**, where exchanges across clasped pairs vanish. -/
theorem cutValue_eq
    (hexchange : ∀ (col : Fin (k + 2) → LeafSite g (k + 2)), IsFramePlaces col →
      ∀ a b, col a = .pair b true → ∀ (S : Finset (Fin (k + 2)))
        (X Y : FreeLieAlgebra ℚ (Fin (k + 2))), a ∉ S → b ∉ S → Bracketing S X →
        Bracketing (insert b S)ᶜ Y →
        φ col ⁅fromRoot (genFamily ℚ) a X + fromRoot (genFamily ℚ) b X,
          fromRoot (genFamily ℚ) b Y⁆ = 0)
    (G : Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g) {y y' : W}
    (hy : IsCutValue (φ (n := k + 2)) LeafSite.colour (fun a => .pair a true) G col y)
    (hy' : IsCutValue (φ (n := k + 2)) LeafSite.colour (fun a => .pair a true) G col y') :
    y = y' := by
  obtain ⟨C, _, D, e, l, hc, hD, hG, rfl⟩ := hy
  obtain ⟨C', _, D', e', l', hc', hD', hG', rfl⟩ := hy'
  have hcard : (cutSlots D).card = (cutSlots D').card := by
    rw [card_cutSlots hc, card_cutSlots hc']
    have h := Fintype.card_congr e
    have h' := Fintype.card_congr e'
    simp only [Fintype.card_sum] at h h'
    omega
  classical
  -- change the cut edge by edge
  generalize hN : (cutSlots D' \ cutSlots D).card = N
  induction N using Nat.strong_induction_on generalizing D l with
  | _ N ih =>
    by_cases hsub : cutSlots D' ⊆ cutSlots D
    · obtain ⟨u, hu, rfl⟩ := exists_equiv_of_cutSlots_eq hc hc' hG hG'
        (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
      rw [← value_map_legs φ hrestrict col hc hD e e' u hu l]
      exact congrArg (φ _)
        (lift_word_eq_lift_word isInfinitesimalBraid_genFamily hc' hD' e'.injective _ _)
    obtain ⟨p, hp', hp⟩ := Finset.not_subset.mp hsub
    obtain ⟨-, -, q, -, -, hGpq, hq'⟩ := exists_of_mem_cutSlots hc' hG' hp'
    have hpq : D.pair (Sum.inl p) = Sum.inl q := by
      have h := pair_keep_of_forall_ne (x := Sum.inl p) hG fun cb h =>
        hp (mem_cutSlots.mpr ⟨cb, h⟩)
      rwa [hGpq] at h
    obtain ⟨c, β, s, t, hs, ht, hsn, htn, hsA, htA⟩ :=
      exists_crossing hc hD hG hc' hG' hp' hq' hpq
    set a : L ⊕ C × Bool := Sum.inr (c, β)
    set b : L ⊕ C × Bool := Sum.inr (c, !β)
    set P := cutPlaces LeafSite.colour (fun a => LeafSite.pair (g := g) a true) col e with hP
    obtain ⟨E, hcE, hE, hq₁, hp₁, hst, hsame, hval⟩ := exists_exchange
      isInfinitesimalBraid_genFamily (φ P) e hc hD hpq hs ht hsA htA
      fun S U Y haS hbS hU hY => by
        rw [add_comm (fromRoot (genFamily ℚ) (e a) U)]
        exact hexchange P (isFramePlaces_cutPlaces col e) (e b) (e a)
          (by simp [hP, cutPlaces, a, b]) S U Y hbS haS hU hY
    have hqp : D.pair (Sum.inl q) = Sum.inl p := by rw [← hpq, D.pair_pair]
    have hsa : D.pair (Sum.inl s) = Sum.inr a := by rw [← hs, D.pair_pair]
    have htb : D.pair (Sum.inl t) = Sum.inr b := by rw [← ht, D.pair_pair]
    have hts : E.pair (Sum.inl t) = Sum.inl s := by rw [← hst, E.pair_pair]
    have haq : E.pair (Sum.inr a) = Sum.inl q := by rw [← hq₁, E.pair_pair]
    have hbp : E.pair (Sum.inr b) = Sum.inl p := by rw [← hp₁, E.pair_pair]
    have hGst := pair_of_cut hG hs ht
    have hab : a ≠ b := by simp [a, b]
    have hGE : IsCut G E := fun x => by
      by_cases h₁ : x = Sum.inl p
      · subst h₁
        rw [show keep (C × Bool) (Sum.inl p : HalfEdge (Fin k) L) = Sum.inl p from rfl, hp₁,
          hGpq, show glued E (Sum.inr b) = E.pair (Sum.inr (Sum.inr (c, !!β))) from rfl,
          Bool.not_not, haq]
        rfl
      by_cases h₂ : x = Sum.inl q
      · subst h₂
        rw [show keep (C × Bool) (Sum.inl q : HalfEdge (Fin k) L) = Sum.inl q from rfl, hq₁,
          show G.pair (Sum.inl q) = Sum.inl p by rw [← hGpq, G.pair_pair],
          show glued E (Sum.inr a) = E.pair (Sum.inr (Sum.inr (c, !β))) from rfl, hbp]
        rfl
      by_cases h₃ : x = Sum.inl s
      · subst h₃
        rw [show keep (C × Bool) (Sum.inl s : HalfEdge (Fin k) L) = Sum.inl s from rfl, hst,
          hGst]
        rfl
      by_cases h₄ : x = Sum.inl t
      · subst h₄
        rw [show keep (C × Bool) (Sum.inl t : HalfEdge (Fin k) L) = Sum.inl t from rfl, hts,
          show G.pair (Sum.inl t) = Sum.inl s by rw [← hGst, G.pair_pair]]
        rfl
      have hne : ∀ r : Fin k × Fin 3, x ≠ Sum.inl r → keep (C × Bool) x ≠ Sum.inl r := by
        rintro r hr h
        rcases x with r' | m
        · exact hr (congrArg Sum.inl (Sum.inl_injective h))
        · exact Sum.inr_ne_inl h
      have h₅ : keep (C × Bool) x ≠ Sum.inr a ∧ keep (C × Bool) x ≠ Sum.inr b := by
        rcases x with r | m <;> simp [keep, a, b]
      rw [hsame _ (hne p h₁) (hne q h₂) (hne s h₃) (hne t h₄) h₅.1 h₅.2, hG x]
      rcases hz : D.pair (keep (C × Bool) x) with r | m | ⟨d, ε⟩
      · rfl
      · rfl
      change D.pair (Sum.inr (Sum.inr (d, !ε))) = E.pair (Sum.inr (Sum.inr (d, !ε)))
      by_cases hd : d = c
      · subst hd
        have h' : keep (C × Bool) x = D.pair (Sum.inr (Sum.inr (d, ε))) := by
          rw [← hz, D.pair_pair]
        rcases Bool.eq_or_eq_not ε β with rfl | rfl
        · exact absurd (h'.trans hs) (hne s h₃)
        · exact absurd (h'.trans ht) (hne t h₄)
      refine (hsame _ Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl ?_ ?_).symm <;>
        simp [a, b, hd]
    have hmem : ∀ r, r ∈ cutSlots D → r ≠ s → r ≠ t → r ∈ cutSlots E := fun r hr hrs hrt => by
      obtain ⟨cb, h⟩ := mem_cutSlots.mp hr
      refine mem_cutSlots.mpr ⟨cb, ?_⟩
      rw [hsame _ ?_ ?_ (fun e => hrs (Sum.inl_injective e)) (fun e => hrt (Sum.inl_injective e))
        Sum.inl_ne_inr Sum.inl_ne_inr, h]
      · rintro e; rw [e, hpq] at h; exact Sum.inl_ne_inr h
      · rintro e; rw [e, hqp] at h; exact Sum.inl_ne_inr h
    have hlt : (cutSlots D' \ cutSlots E).card < N := by
      rw [← hN]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr => ?_).mpr
        ⟨p, Finset.mem_sdiff.mpr ⟨hp', hp⟩, fun h => (Finset.mem_sdiff.mp h).2
          (mem_cutSlots.mpr ⟨_, hp₁⟩)⟩)
      obtain ⟨hr', hrE⟩ := Finset.mem_sdiff.mp hr
      exact Finset.mem_sdiff.mpr ⟨hr', fun hrD =>
        hrE (hmem r hrD (fun e => hsn (e ▸ hr')) fun e => htn (e ▸ hr'))⟩
    have hcardE : (cutSlots E).card = (cutSlots D').card := by
      rw [card_cutSlots hcE, ← card_cutSlots hc, hcard]
    rw [congrArg (φ P) (lift_word_eq_lift_word isInfinitesimalBraid_genFamily hc hD
      e.injective l b), hval]
    exact ih _ hlt E a hcE hE hGE hcardE rfl

end FiniteTypeFoundations.CylinderLie

end
