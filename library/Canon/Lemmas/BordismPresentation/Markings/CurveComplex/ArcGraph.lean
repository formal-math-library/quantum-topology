/-
The flag complex of the arc graph of a Farey set is simply connected.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.FlagWalks
import Canon.Lemmas.FareySet.Unicorn.Paths

/-!
# The arc complex of a Farey set

Fix an arc.  Among the crossings of a finite family of arcs with it take the first one and replace
the crossing arc by the unicorn arc there: it misses whatever misses that arc and crosses the fixed
arc less often.  So closed walks shrink to the star of the fixed arc.

## Main results

* `BordismPresentation.ArcComplex.exists_surgery`: the replacement.
* `BordismPresentation.ArcComplex.exists_walk_avoiding`: walks which keep what both ends avoid.
* `BordismPresentation.ArcComplex.walkHomotopic_nil`: every closed walk is null.
-/

namespace BordismPresentation.ArcComplex

open FareySet SimpleGraph FlagWalks

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]

omit [IsFareyAction G C] in
/-- Compatible arcs are near in the arc graph. -/
theorem near_of_compatible {a b : ArcOrbit C G} (h : ArcOrbit.Compatible a b) :
    Near (arcGraph G C) a b :=
  or_iff_not_imp_left.2 fun e => ⟨e, .inl h⟩

/-- Near arcs are compatible. -/
theorem compatible_of_near {a b : ArcOrbit C G} (h : Near (arcGraph G C) a b) :
    ArcOrbit.Compatible a b := by
  rcases h with rfl | h
  · exact ArcOrbit.compatible_self a
  · exact h.2.elim id fun k => k.symm

/-- The number of lifts of the arc `v` which cross the chord `s`. -/
noncomputable def cost (s : C × C) (v : ArcOrbit C G) : ℕ :=
  {t : Sym2 C | Quotient.mk (pairSetoid C G) t = v.1 ∧ Crosses s(s.1, s.2) t}.ncard

/-- The cost is the number of crossing translates of any lift. -/
theorem cost_eq {s t : C × C} {v : ArcOrbit C G} (ht : IsLift t v) :
    cost s v = crossCount G s t := by
  have : {x : Sym2 C | Quotient.mk (pairSetoid C G) x = v.1 ∧ Crosses s(s.1, s.2) x} =
      (fun g : G => s((g • t).1, (g • t).2)) '' {g | Cr s (g • t)} := by
    ext x
    constructor
    · rintro ⟨hx, hc⟩
      obtain ⟨g, rfl⟩ := Quotient.exact (ht.trans hx.symm)
      exact ⟨g, hc, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨ht.smul g, hg⟩
  rw [cost, this, Set.ncard_image_of_injective _ fun g k e => eq_of_samePair ht.isSimplePair e]
  rfl

/-- The corner at a crossing misses a chord which misses the crossing arc and crosses no
earlier. -/
theorem miss_corner {P : Placement G C} {a b d : C × C} {h : G} (hh : Cr a (h • b))
    (hbd : Miss G b d)
    (hmin : ∀ k : G, Cr a (k • d) → P.pos a (h • b) ≤ P.pos a (k • d)) :
    Miss G (corner a (h • b)) d := by
  intro k hc
  have hmiss : ¬ Cr (h • b) (k • d) := fun hx => by
    rw [cr_smul_left_iff, smul_smul] at hx
    exact hbd _ hx
  rcases P.cr_of_cr_corner hh hc with ⟨hk, hle⟩ | ⟨hk, -⟩
  · rcases P.concurrent hh hk (le_antisymm (hmin k hk) hle) with e | e
    · refine not_crosses_of_mem (Sym2.mem_mk_right _ _) (?_ : (h • b).1 ∈ _) hc
      rw [← (e : s((h • b).1, (h • b).2) = _)]
      exact Sym2.mem_mk_left _ _
    · exact hmiss e.1
  · exact hmiss hk

variable (P : Placement G C) (hinner : ∀ a b : C, a ≠ b → IsInnerPair s(a, b))
  (hfin : ∀ s t : C × C, IsSimplePair G s(s.1, s.2) →
    IsSimplePair G s(t.1, t.2) → {g : G | Cr s (g • t)}.Finite)

include hinner hfin in
/-- **Surgery.**  If some arc of a finite family crosses the arc `q`, one of them can be replaced
by a unicorn arc which crosses `q` less often and misses the arcs of the family missing it. -/
theorem exists_surgery {q : ArcOrbit C G} {s : C × C} (hs : IsLift s q)
    (l : List (ArcOrbit C G)) (hl : ∃ d ∈ l, ¬ ArcOrbit.Compatible q d) :
    ∃ r ∈ l, ∃ c, cost s c < cost s r ∧ ArcOrbit.Compatible c r ∧ c ∈ P.unicornSet q r ∧
      ∀ d ∈ l, ArcOrbit.Compatible r d → ArcOrbit.Compatible c d := by
  choose ℓ hℓ using fun v : ArcOrbit C G => exists_isLift v
  set Q : Set (ArcOrbit C G × G) := {x | x.1 ∈ l ∧ Cr s (x.2 • ℓ x.1)}
  have hQ : Q.Finite := by
    refine Set.Finite.subset (((l.finite_toSet).biUnion fun v _ =>
      ((Set.finite_singleton v).prod (hfin s (ℓ v) hs.isSimplePair (hℓ v).isSimplePair)))) ?_
    rintro ⟨v, g⟩ ⟨hv, hg⟩
    exact Set.mem_biUnion (show v ∈ {x | x ∈ l} from hv) ⟨rfl, hg⟩
  obtain ⟨d₀, hd₀, hcr⟩ := hl
  have hne : ¬ Miss G s (ℓ d₀) := fun hm => hcr ((compatible_iff_miss hs (hℓ d₀)).2 hm)
  simp only [Miss, not_forall, not_not] at hne
  obtain ⟨g₀, hg₀⟩ := hne
  obtain ⟨⟨r, h⟩, ⟨hr, hh⟩, hmin⟩ :=
    hQ.exists_minimalFor (fun x => P.pos s (x.2 • ℓ x.1)) _ ⟨(d₀, g₀), hd₀, hg₀⟩
  have hle : ∀ v ∈ l, ∀ k : G, Cr s (k • ℓ v) → P.pos s (h • ℓ r) ≤ P.pos s (k • ℓ v) :=
    fun v hv k hk => le_of_not_gt fun hlt =>
      (hmin (j := (v, k)) ⟨hv, hk⟩ hlt.le).not_gt hlt
  have hfirst : P.IsFirst s (ℓ r) h := ⟨hh, hle r hr⟩
  have hsimple := hfirst.unicorn.isSimplePair hs.isSimplePair (hℓ r).isSimplePair
  obtain ⟨c, hc⟩ := Placement.exists_isLift_eq hinner hsimple
  refine ⟨r, hr, c, ?_,
    (compatible_iff_miss hc (hℓ r)).2 fun k => hfirst.not_cr (hℓ r).isSimplePair k,
    ⟨s, ℓ r, _, hs, hℓ r, hc, hfirst.unicorn.onPath⟩, fun d hd hrd => ?_⟩
  · rw [cost_eq hc, cost_eq (hℓ r)]
    exact hfirst.crossCount_lt hs.isSimplePair (hfin _ _ hs.isSimplePair (hℓ r).isSimplePair)
  · exact (compatible_iff_miss hc (hℓ d)).2
      (miss_corner hh ((compatible_iff_miss (hℓ r) (hℓ d)).1 hrd) (hle d hd))

include hinner hfin in
/-- Two arcs are joined by a walk of arcs avoiding everything both avoid, for any notion of
avoidance kept by unicorn arcs. -/
theorem exists_walk_avoiding (A : Set (ArcOrbit C G))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ f ∈ P.unicornSet a b, f ∈ A) {q r : ArcOrbit C G}
    (hq : q ∈ A) (hr : r ∈ A) : ∃ p : (arcGraph G C).Walk q r, ∀ x ∈ p.support, x ∈ A := by
  obtain ⟨s, hs⟩ := exists_isLift q
  induction hN : cost s r using Nat.strong_induction_on generalizing r with
  | _ N ih =>
  by_cases hc : ArcOrbit.Compatible q r
  · rcases near_of_compatible hc with rfl | h
    · exact ⟨.nil, by simp [hq]⟩
    · exact ⟨.cons h .nil, by simp [hq, hr]⟩
  obtain ⟨r', hr', c, hlt, hcr, hmem, -⟩ := exists_surgery P hinner hfin hs [r] ⟨r, by simp, hc⟩
  obtain rfl : r' = r := by simpa using hr'
  obtain ⟨p, hp⟩ := ih _ (hN ▸ hlt) (hA q hq _ hr c hmem) rfl
  refine ⟨p.append (stepWalk (near_of_compatible hcr)), fun x hx => ?_⟩
  rw [Walk.mem_support_append_iff] at hx
  refine hx.elim (hp x) fun hx => ?_
  by_cases e : c = r'
  · subst e
    obtain rfl : x = c := by simpa using hx
    exact hr
  · rw [stepWalk_of_adj ((near_of_compatible hcr).resolve_left e)] at hx
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    exacts [hA q hq _ hr _ hmem, hr]

include P hinner hfin in
/-- **The arc complex is simply connected:** every closed walk of arcs is null over triangles. -/
theorem walkHomotopic_nil {u : ArcOrbit C G} (p : (arcGraph G C).Walk u u) :
    WalkHomotopic (triangleCells (arcGraph G C)) p .nil := by
  classical
  obtain ⟨s, hs⟩ := exists_isLift u
  suffices ∀ N, ∀ {v : ArcOrbit C G} (p : (arcGraph G C).Walk v v),
      (p.support.map (cost s)).sum = N → WalkHomotopic (triangleCells (arcGraph G C)) p .nil from
    this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v p hN
  by_cases hall : ∀ x ∈ p.support, ArcOrbit.Compatible u x
  · exact cone_nil p fun x hx => near_of_compatible (hall x hx).symm
  push Not at hall
  obtain ⟨r, hr, c, hlt, hcr, -, hmiss⟩ := exists_surgery P hinner hfin hs p.support hall
  set f : ArcOrbit C G → ArcOrbit C G := fun x => if x = r then c else x with hfdef
  have hid : ∀ a ∈ {x | x ∈ p.support}, Near (arcGraph G C) a (f a) := fun a _ => by
    simp only [hfdef]
    split_ifs with e
    · exact e ▸ near_of_compatible hcr.symm
    · exact .refl a
  have hf : ∀ a ∈ {x | x ∈ p.support}, ∀ b ∈ {x | x ∈ p.support}, (arcGraph G C).Adj a b →
      Near (arcGraph G C) (f a) (f b) ∧ Near (arcGraph G C) a (f b) := by
    intro a ha b hb hab
    have hab' : ArcOrbit.Compatible a b := compatible_of_near (.inr hab)
    simp only [hfdef]
    split_ifs with e1 e2 e2
    · exact absurd (e1.trans e2.symm) hab.ne
    · exact ⟨near_of_compatible (hmiss b hb (e1 ▸ hab')), .inr hab⟩
    · refine ⟨?_, ?_⟩ <;> exact near_of_compatible (hmiss a ha (e2 ▸ hab'.symm)).symm
    · exact ⟨.inr hab, .inr hab⟩
  obtain ⟨p', hp', hw⟩ := exists_moved _ f hid hf (cost s) p fun x hx => hx
  have hsum : (p.support.map (cost s ∘ f)).sum < (p.support.map (cost s)).sum := by
    refine List.sum_lt_sum _ _ (fun x _ => ?_) ⟨r, hr, ?_⟩
    · simp only [Function.comp_apply, hfdef]
      split_ifs with e
      · exact e ▸ hlt.le
      · exact le_rfl
    · simpa [hfdef] using hlt
  have h0 := ih _ (hN ▸ hw.trans_lt hsum) p' rfl
  refine hp'.trans ?_
  have h1 := (h0.append_left (stepWalk (hid v p.start_mem_support))).append_right
    (stepWalk (hid v p.end_mem_support).symm)
  rw [Walk.append_nil] at h1
  exact h1.trans (stepWalk_back _ _)

end BordismPresentation.ArcComplex
