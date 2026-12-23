/-
Three pairwise compatible arcs of a modular surface group and the axes which they avoid together.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Lemmas.Surface.CurveGraph.ChainAxis
import Canon.Lemmas.Surface.CurveGraph.CompatibleArcs

/-!
# Compatible triples of arcs

Let `Γ` uniformise a surface of genus `g` with `n` punctures, `3 g + n ≥ 6`.  Two compatible arcs
avoid a common axis, the axis of one of their boundary chains.  So do three, unless all regions
which they cut out lie round punctures; then a spoke from one of these punctures replaces the
triangle by three triangles whose ends reach more punctures.  So every triangle of the arc graph
is null modulo the triangles of arcs with a common axis.

## Main definitions and results

* `BordismPresentation.CurveComplex.goodTriangles`: the triangles avoided by one axis.
* `BordismPresentation.CurveComplex.exists_axis_of_compatible`: the axis of two arcs.
* `BordismPresentation.CurveComplex.triangle_null`: the reduction of all triangles to good ones.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular Surface

namespace BordismPresentation.CurveComplex

section Regions

variable {G C S Ec ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
  [TopologicalSpace S] [TopologicalSpace Ec] [MulAction G Ec] [SimplyConnectedSpace Ec]
  {p : Ec → S} {cusp : C → Filter Ec} {A : Set (ArcOrbit C G)}

/-- If at most `m` compatible arcs are edges of a triangulation with at least `6 m` oriented edges
and every boundary chain has a monodromy fixing a cusp, then all their chains go round punctures. -/
theorem exists_puncturedChain (T : IdealTriangulation G p cusp ι)
    (hA : A.Pairwise ArcOrbit.Compatible)
    (hfin : A.Finite) {m : ℕ} (hcard : A.ncard ≤ m) (hne : ∃ s, IsFamilyLift A s)
    (hAT : ∀ s, IsFamilyLift A s → T.IsEdge s(s.1, s.2))
    (hinner : ∀ a b : C, a ≠ b → ∃ c, SBtw.sbtw a c b) (htr : HasTranslations G C)
    (hbig : 6 * m ≤ Nat.card T.OrientedEdges)
    (hfix : ∀ (z : ℤ → C) (k : ℤ) (g : G), IsBoundaryChain A z → 0 < k →
      (∀ i, z (i + k) = g • z i) → ∃ c : C, g • c = c)
    (E : Equiv.Perm (familyLifts A))
    (hE : ∀ s : familyLifts A, IsNext A (s : C × C) (E s : C × C))
    (hsmul : ∀ (g : G) (s : familyLifts A), E (g • s) = g • E s) :
    Nat.card T.OrientedEdges = 6 * m ∧ ∀ s, ∃ c, IsPuncturedChain A (chainOf E s) c := by
  classical
  have : Finite (OrientedArcs A) := finite_orientedArcs hfin
  set σ := orbitPerm E hsmul with hσ
  choose k g hk hg hiff using exists_monodromy E hsmul hfin
  have hz := isBoundaryChain_chainOf E hE
  have hex : ∀ s, ∃ c, g s • c = c ∧ (g s = 1 → c = chainOf E s 0) ∧
      IsCentre (chainOf E s) c := fun s => by
    rcases eq_or_ne (g s) 1 with h1 | h1
    · exact ⟨_, by rw [h1, one_smul], fun _ => rfl,
        (hz s).isCentre_of_periodic hA (hk s) (fun i => by rw [hg, h1, one_smul]) 0⟩
    · obtain ⟨c, hc⟩ := hfix _ _ _ (hz s) (hk s) (hg s)
      exact ⟨c, hc, fun e => absurd e h1,
        (hz s).isCentre_of_smul_eq hA (hg s) h1 hc (hk s) htr⟩
  choose c hc hc1 hcc using hex
  have key : ∀ s₀ : familyLifts A, g s₀ ≠ 1 ∧ Nat.card T.OrientedEdges = 6 * m := by
    intro s₀
    let out : OrientedArcs A → familyLifts A := fun o =>
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) o).out.out
    let rep : OrientedArcs A → familyLifts A := fun o =>
      if σ.SameCycle (Quotient.mk _ s₀) o then s₀ else out o
    have hrep : ∀ o (i : ℤ), rep ((σ ^ i) o) = rep o := fun o i => by
      have : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) ((σ ^ i) o) = Quotient.mk _ o :=
        Quotient.sound (Equiv.Perm.sameCycle_zpow_left.2 (Equiv.Perm.SameCycle.refl σ o))
      simp only [rep, out, this, Equiv.Perm.sameCycle_zpow_right]
    have hcyc : ∀ o, σ.SameCycle (Quotient.mk _ (rep o)) o := fun o => by
      simp only [rep]
      split
      · assumption
      · simp only [out, Quotient.out_eq]
        exact Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) o
    have hper : ∀ o (i : ℤ), (σ ^ i) (Quotient.mk _ (rep o)) = Quotient.mk _ (rep o) →
        ∃ h : G, h • c (rep o) = c (rep o) ∧
          ∀ l, chainOf E (rep o) (l + i) = h • chainOf E (rep o) l := fun o i hi => by
      obtain ⟨j, rfl⟩ := (hiff (rep o) i).1 hi
      refine ⟨g (rep o) ^ j, MulAction.mem_stabilizer_iff.1
        (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 (hc _)) j), fun l => ?_⟩
      rw [mul_comm]
      exact smul_zpow_chain (hg _) l j
    have h3 := T.card_orientedEdges_le hA hAT hinner E hE hsmul rep c hrep hcyc
      (fun o => hcc _) hper hfin hne
    have h4 : Nat.card (OrientedArcs A) ≤ 2 * m := (card_orientedArcs_le hfin).trans (by omega)
    have h5 := h3.trans (Nat.mul_le_mul_left 3
      (Finite.card_subtype_le (α := OrientedArcs A) _))
    refine ⟨fun h1 => ?_, by omega⟩
    have hlt : Nat.card {o : OrientedArcs A //
        o = Quotient.mk _ (rep o) → c (rep o) ≠ chainOf E (rep o) 0} <
        Nat.card (OrientedArcs A) := by
      refine Finite.card_subtype_lt (x := Quotient.mk _ s₀) fun hgood => ?_
      have hr : rep (Quotient.mk _ s₀) = s₀ := if_pos (Equiv.Perm.SameCycle.refl σ _)
      rw [hr] at hgood
      exact hgood rfl (hc1 _ h1)
    omega
  obtain ⟨s, hs⟩ := hne
  exact ⟨(key ⟨s, hs⟩).2, fun s => ⟨c s, hz s, hcc s, (hz s).ne_fixed hA (hg s) (key s).1 (hc s),
    (hz s).sbtw_fixed hA (hg s) (key s).1 (hc s)⟩⟩

/-- The orbit of a puncture with all regions of a family round it is the end of no arc of the
family. -/
theorem centre_notMem_ends (hA : A.Pairwise ArcOrbit.Compatible) {z : ℤ → C} {c : C}
    (h : IsPuncturedChain A z c) {a : ArcOrbit C G} (ha : a ∈ A) :
    (CuspOrbit.mk c : CuspOrbit C G) ∉ a.ends := by
  rintro ⟨s, hs, d, hd, e⟩
  induction s using Sym2.ind with
  | _ x y =>
    obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 e.symm
    have hxy : IsFamilyLift A (x, y) := ⟨a, ha, hs⟩
    have hl := hxy.smul k
    rcases Sym2.mem_iff.1 hd with rfl | rfl
    · exact h.not_isFamilyLift hA (k • y) (hk ▸ hl)
    · exact h.not_isFamilyLift hA (k • x) (hk ▸ hl.swap)

omit [IsFareyAction G C] in
/-- The ends of a lift are ends of its arc. -/
theorem mem_ends_of_isLift {a : ArcOrbit C G} {s : C × C} (hs : IsLift s a) :
    (CuspOrbit.mk s.1 : CuspOrbit C G) ∈ a.ends ∧ (CuspOrbit.mk s.2 : CuspOrbit C G) ∈ a.ends :=
  ⟨⟨_, hs, s.1, Sym2.mem_mk_left _ _, rfl⟩, ⟨_, hs, s.2, Sym2.mem_mk_right _ _, rfl⟩⟩

omit [IsFareyAction G C] in
/-- An end of an arc is the first cusp of one of its lifts, up to translation. -/
theorem exists_isLift_fst {a : ArcOrbit C G} {q : CuspOrbit C G} (hq : q ∈ a.ends) :
    ∃ s : C × C, IsLift s a ∧ CuspOrbit.mk s.1 = q := by
  obtain ⟨s, hs, d, hd, rfl⟩ := hq
  induction s using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.1 hd with rfl | rfl
    · exact ⟨(d, y), hs, rfl⟩
    · exact ⟨(d, x), IsLift.congr (s := (x, d)) hs Sym2.eq_swap, rfl⟩

/-- A spoke of a region round a puncture: an arc compatible with the family which joins the puncture
to the first cusp of a given lift. -/
theorem exists_spoke (hA : A.Pairwise ArcOrbit.Compatible)
    (hinner : ∀ a b : C, a ≠ b → IsInnerPair s(a, b)) {z : ℤ → C} {c : C}
    (h : IsPuncturedChain A z c) :
    ∃ f : ArcOrbit C G, (∀ a ∈ A, ArcOrbit.Compatible a f) ∧
      CuspOrbit.mk c ∈ f.ends ∧ CuspOrbit.mk (z 0) ∈ f.ends := by
  have hsimple : IsSimplePair G s(c, z 0) := by
    refine ⟨by simpa using (h.ne 0).symm, fun k => ?_⟩
    rw [Sym2.map_mk]
    exact h.not_crosses_spokes hA k 0 0
  set f : ArcOrbit C G := ArcOrbit.mk _ (hinner _ _ (h.ne 0).symm) hsimple
  have hl : IsLift (c, z 0) f := rfl
  refine ⟨f, fun a ha => ?_, mem_ends_of_isLift hl⟩
  obtain ⟨s, hs⟩ := exists_isLift a
  refine (compatible_iff_miss hs hl).2 fun k hcr => ?_
  rw [← cr_smul_iff k⁻¹, inv_smul_smul] at hcr
  exact h.not_crosses_spoke hA 0 ⟨a, ha, hs.smul k⁻¹⟩ hcr.symm

end Regions

variable {Γ : Subgroup SL(2, ℤ)}

/-- The triangles of the arc graph whose three arcs avoid one axis. -/
def goodTriangles (Γ : Subgroup SL(2, ℤ)) (a : ArcOrbit Cusp (deckGroup Γ)) :
    Set ((arcGraph (deckGroup Γ) Cusp).Walk a a) :=
  {p | p.length = 3 ∧ ∃ c, ∀ x ∈ p.support, ArcAvoids x c}

variable (hΓ : IsModularSurfaceGroup Γ) {g n : ℕ} (hidx : Γ.index = 6 * (2 * g + n - 2))
  (hn : 0 < n) (hgn : 6 ≤ 3 * g + n)
include hΓ hidx hn hgn

/-- At most three compatible arcs either avoid the axis of one of their boundary chains, or fill
the surface: then there are at most three punctures and all regions lie round punctures. -/
theorem exists_axis_or_punctured [IsFareyAction (deckGroup Γ) Cusp]
    {A : Set (ArcOrbit Cusp (deckGroup Γ))} (hA : A.Pairwise ArcOrbit.Compatible)
    (hfin : A.Finite) (hcard : A.ncard ≤ 3) (hne : A.Nonempty) :
    (∃ c : AxisClass Γ, (∀ a ∈ A, ArcAvoids a c) ∧
        ∀ d, (∀ a ∈ A, ArcAvoids a d) → c = d ∨ (axisGraph Γ).Adj c d) ∨
      (A.ncard = 3 ∧ n ≤ 3 ∧ ∀ s : Cusp × Cusp, IsFamilyLift A s →
        ∃ (z : ℤ → Cusp) (c : Cusp), IsPuncturedChain A z c ∧ z 0 = s.1) := by
  refine or_iff_not_imp_left.2 fun hno => ?_
  have hall : ∀ a ∈ A, ∀ b ∈ A, ArcOrbit.Compatible a b := fun a ha b hb =>
    (eq_or_ne a b).elim (fun e => e ▸ ArcOrbit.compatible_self a) (hA ha hb)
  obtain ⟨E, hE, hsmul⟩ := exists_nextPerm hΓ.isCusped hfin
  obtain ⟨_, T₀, hT₀⟩ := hΓ.exists_triangulation
  obtain ⟨T, -, hT⟩ := T₀.exists_subset_arcs hA
  have hAT : ∀ s, IsFamilyLift A s → T.IsEdge s(s.1, s.2) := by
    rintro s ⟨q, hq, hs⟩
    obtain ⟨t, ht, he⟩ := hT hq
    obtain ⟨k, e⟩ := Quotient.exact (ht.trans hs.symm)
    exact e ▸ (T.isEdge_map_smul_iff k).2 he
  have hedges : Nat.card T.OrientedEdges = Γ.index := by
    rw [← hT₀, IdealTriangulation.card_orientedEdges, IdealTriangulation.card_orientedEdges]
  obtain ⟨q, hq⟩ := hne
  obtain ⟨s, hs⟩ := exists_isLift q
  have hfix : ∀ (z : ℤ → Cusp) (k : ℤ) (γ : deckGroup Γ), IsBoundaryChain A z → 0 < k →
      (∀ i, z (i + k) = γ • z i) → ∃ c : Cusp, γ • c = c := fun z k γ hz hk hper => by
    by_contra! hc
    obtain ⟨δ, hδ, htr, e⟩ := hΓ.exists_two_lt_abs_trace γ hc
    obtain ⟨c, -, h1, h2⟩ := exists_axisClass_of_chain htr hk.ne'
      (fun i => (hper i).trans (e _)) hall hz hδ
    exact hno ⟨c, h1, h2⟩
  obtain ⟨h18, hp⟩ := exists_puncturedChain (m := A.ncard) T hA hfin le_rfl ⟨s, q, hq, hs⟩ hAT
    (fun a b hab => isInnerPair_cusp a b hab a b rfl) hasTranslations (by omega) hfix E hE hsmul
  refine ⟨by omega, by omega, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := hp ⟨t, ht⟩
  exact ⟨_, c, hc, by simp [chainOf]⟩

/-- **Two compatible arcs avoid a common axis**, equal or adjacent to all others which both
avoid. -/
theorem exists_axis_of_compatible {a b : ArcOrbit Cusp (deckGroup Γ)}
    (hab : ArcOrbit.Compatible a b) :
    ∃ c : AxisClass Γ, ArcAvoids a c ∧ ArcAvoids b c ∧
      ∀ d, ArcAvoids a d → ArcAvoids b d → c = d ∨ (axisGraph Γ).Adj c d := by
  have := hΓ.isFareyAction
  have hA : ({a, b} : Set (ArcOrbit Cusp (deckGroup Γ))).Pairwise ArcOrbit.Compatible :=
    Set.pairwise_pair.2 fun _ => ⟨hab, hab.symm⟩
  rcases exists_axis_or_punctured hΓ hidx hn hgn hA (Set.toFinite _)
    ((Set.ncard_insert_le _ _).trans (by simp)) (Set.insert_nonempty a _) with
    ⟨c, h1, h2⟩ | ⟨h3, -⟩
  · exact ⟨c, h1 a (Set.mem_insert a _), h1 b (Set.mem_insert_of_mem a rfl), fun d ha hb =>
      h2 d (by rintro x (rfl | rfl) <;> assumption)⟩
  · have := Set.ncard_insert_le a ({b} : Set (ArcOrbit Cusp (deckGroup Γ)))
    rw [Set.ncard_singleton] at this
    omega

variable (horbits : Nat.card (CuspOrbit Cusp (deckGroup Γ)) = n)
include horbits

/-- **Triangles of arcs.** Every triangle of the arc graph is null modulo the good triangles. -/
theorem triangle_null {a b e : ArcOrbit Cusp (deckGroup Γ)}
    (hab : (arcGraph (deckGroup Γ) Cusp).Adj a b) (hbe : (arcGraph (deckGroup Γ) Cusp).Adj b e)
    (hea : (arcGraph (deckGroup Γ) Cusp).Adj e a) :
    SimpleGraph.WalkHomotopic (goodTriangles Γ) (.cons hab (.cons hbe (.cons hea .nil))) .nil := by
  have := hΓ.isFareyAction
  have : Finite (CuspOrbit Cusp (deckGroup Γ)) := Nat.finite_of_card_ne_zero (by omega)
  have hcomp : ∀ {x y}, (arcGraph (deckGroup Γ) Cusp).Adj x y → ArcOrbit.Compatible x y :=
    fun h => h.2.elim id ArcOrbit.Compatible.symm
  induction hk : n - (a.ends ∪ b.ends ∪ e.ends).ncard using Nat.strong_induction_on
    generalizing a b e with
  | _ k ih =>
  subst hk
  set A : Set (ArcOrbit Cusp (deckGroup Γ)) := {a, b, e}
  have hA : A.Pairwise ArcOrbit.Compatible := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
    exacts [absurd rfl hxy, hcomp hab, hcomp hea.symm, hcomp hab.symm, absurd rfl hxy, hcomp hbe,
      hcomp hea, hcomp hbe.symm, absurd rfl hxy]
  have hcard : A.ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
  rcases exists_axis_or_punctured hΓ hidx hn hgn hA (Set.toFinite _) hcard
    (Set.insert_nonempty a _) with ⟨c, h1, -⟩ | ⟨-, h3, hp⟩
  · exact .of_mem ⟨rfl, c, fun x hx => h1 x (by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [A])⟩
  set U := a.ends ∪ b.ends ∪ e.ends with hU
  have hends : ∀ x : ArcOrbit Cusp (deckGroup Γ), x.ends.Nonempty := fun x => by
    obtain ⟨s, hs⟩ := exists_isLift x
    exact ⟨_, (mem_ends_of_isLift hs).1⟩
  have hmem : ∀ x ∈ A, x.ends ⊆ U := by
    rintro x (rfl | rfl | rfl) q hq <;> simp [hU, hq]
  have hcentre : ∀ {z : ℤ → Cusp} {c : Cusp}, IsPuncturedChain A z c →
      (CuspOrbit.mk c : CuspOrbit Cusp (deckGroup Γ)) ∉ U := fun hzc hc => by
    rcases hc with (hc | hc) | hc
    exacts [centre_notMem_ends hA hzc (by simp [A]) hc,
      centre_notMem_ends hA hzc (by simp [A]) hc, centre_notMem_ends hA hzc (by simp [A]) hc]
  have hU2 : U.ncard ≤ 2 := by
    obtain ⟨s, hs⟩ := exists_isLift a
    obtain ⟨z, c, hzc, -⟩ := hp s ⟨a, by simp [A], hs⟩
    have hlt := Set.ncard_lt_card (s := U) fun hu => hcentre hzc (hu ▸ Set.mem_univ _)
    omega
  -- an end which the three pairs lack at most
  obtain ⟨x, hx, q, hq, hqU⟩ : ∃ x ∈ A, ∃ q ∈ x.ends, ∀ r ∈ U, r ≠ q →
      (r ∈ a.ends ∨ r ∈ b.ends) ∧ (r ∈ b.ends ∨ r ∈ e.ends) ∧ (r ∈ e.ends ∨ r ∈ a.ends) := by
    by_contra! hn'
    have hex : ∀ x ∈ A, ∀ q ∈ x.ends, ∃ r ∈ U, r ≠ q ∧
        ¬ ((r ∈ a.ends ∨ r ∈ b.ends) ∧ (r ∈ b.ends ∨ r ∈ e.ends) ∧ (r ∈ e.ends ∨ r ∈ a.ends)) :=
      fun x hx q hq => by
        obtain ⟨r, h1, h2, h3⟩ := hn' x hx q hq
        exact ⟨r, h1, h2, fun ⟨k1, k2, k3⟩ => k3.elim (h3 k1 k2).1 (h3 k1 k2).2⟩
    obtain ⟨qa, hqa⟩ := hends a
    obtain ⟨r, hr, -, hr3⟩ := hex a (by simp [A]) qa hqa
    -- `r` is an end of one arc alone; take it as the puncture to reach
    obtain ⟨x, hx, hrx⟩ : ∃ x ∈ A, r ∈ x.ends := by
      rcases hr with (hr | hr) | hr
      exacts [⟨a, by simp [A], hr⟩, ⟨b, by simp [A], hr⟩, ⟨e, by simp [A], hr⟩]
    obtain ⟨t, ht, htr, ht3⟩ := hex x hx r hrx
    have hsub : U ⊆ ({r, t} : Set (CuspOrbit Cusp (deckGroup Γ))) := fun u hu => by
      by_contra hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      have hsub : ({u, r, t} : Set (CuspOrbit Cusp (deckGroup Γ))) ⊆ U := by
        rintro v (rfl | rfl | rfl) <;> assumption
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_eq_three.2 ⟨u, r, t, hc.1, hc.2, htr.symm, rfl⟩] at this
      omega
    have hcov : ∀ y ∈ A, r ∈ y.ends ∨ t ∈ y.ends := fun y hy => by
      obtain ⟨u, hu⟩ := hends y
      rcases hsub (hmem y hy hu) with rfl | rfl
      exacts [Or.inl hu, Or.inr hu]
    have ka := hcov a (by simp [A])
    have kb := hcov b (by simp [A])
    have ke := hcov e (by simp [A])
    tauto
  obtain ⟨s, hs, hsq⟩ := exists_isLift_fst hq
  obtain ⟨z, c, hzc, hz0⟩ := hp s ⟨x, hx, hs⟩
  obtain ⟨f, hf, hfc, hfq⟩ := exists_spoke hA isInnerPair_cusp hzc
  rw [hz0, hsq] at hfq
  have hadj : ∀ y ∈ A, (arcGraph (deckGroup Γ) Cusp).Adj y f := fun y hy =>
    ⟨fun he => hcentre hzc (hmem y hy (he ▸ hfc)), Or.inl (hf y hy)⟩
  have hsmall : ∀ y z : ArcOrbit Cusp (deckGroup Γ), (∀ r ∈ U, r ≠ q → r ∈ y.ends ∨ r ∈ z.ends) →
      n - (y.ends ∪ z.ends ∪ f.ends).ncard < n - U.ncard := fun y z hyz => by
    have hss : U ⊂ y.ends ∪ z.ends ∪ f.ends := by
      refine ⟨fun r hr => ?_, fun hsub => hcentre hzc (hsub (Or.inr hfc))⟩
      rcases eq_or_ne r q with rfl | hne
      · exact Or.inr hfq
      · exact Or.inl (hyz r hr hne)
    have h1 := Set.ncard_lt_ncard hss (Set.toFinite _)
    have h2 := Set.ncard_le_card (y.ends ∪ z.ends ∪ f.ends)
    omega
  have key : ∀ {y z : ArcOrbit Cusp (deckGroup Γ)} (hy : y ∈ A) (hz : z ∈ A)
      (hyz : (arcGraph (deckGroup Γ) Cusp).Adj y z), (∀ r ∈ U, r ≠ q → r ∈ y.ends ∨ r ∈ z.ends) →
      SimpleGraph.WalkHomotopic (goodTriangles Γ) (.cons hyz .nil)
        (.cons (hadj y hy) (.cons (hadj z hz).symm .nil)) := fun {y z} hy hz hyz h =>
    .of_append_reverse_nil (by
      simpa using ih _ (hsmall y z h) hyz (hadj z hz) (hadj y hy).symm rfl)
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have he : e ∈ A := by simp [A]
  have h1 := key ha hb hab fun r hr hne => (hqU r hr hne).1
  have h2 := key hb he hbe fun r hr hne => (hqU r hr hne).2.1
  have h3' := key he ha hea fun r hr hne => (hqU r hr hne).2.2
  have hall := (h1.append h2).append h3'
  simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at hall
  refine hall.trans ?_
  refine ((SimpleGraph.WalkHomotopic.backtrack (F := goodTriangles Γ)
    (.cons (hadj a ha) .nil) (hadj b hb).symm _).trans ?_)
  refine ((SimpleGraph.WalkHomotopic.backtrack (F := goodTriangles Γ)
    (.cons (hadj a ha) .nil) (hadj e he).symm _).trans ?_)
  exact SimpleGraph.WalkHomotopic.step_back (hadj a ha)

end BordismPresentation.CurveComplex
