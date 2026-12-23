/-
The families of unicorn paths in the arc graph of a Farey set.
-/
import Canon.Lemmas.FareySet.Unicorn.Centre
import Canon.Lemmas.FareySet.Unicorn.Subpath
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Unicorn paths in the arc graph

The arcs of a Farey set without boundary form a graph, with an edge between two different
compatible arcs. To two arcs is attached the union of the four unicorn paths between them.

* `FareySet.arcGraph`, `FareySet.arcGraph_connected`.
* `FareySet.Placement.unicornSet` with `unicornSet_finite`, `unicornSet_subset_pair`,
  `exists_compatible_mem_unicornSet`, `exists_centre_mem_unicornSet`, `exists_subpath`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

variable (G C) in
/-- The arc graph: different arcs are adjacent when they are compatible. -/
def arcGraph : SimpleGraph (ArcOrbit C G) :=
  SimpleGraph.fromRel ArcOrbit.Compatible

/-- A chord is a lift of the arc. -/
def IsLift (s : C × C) (q : ArcOrbit C G) : Prop :=
  Quotient.mk (pairSetoid C G) s(s.1, s.2) = q.1

/-- A chord lifts one arc only. -/
theorem IsLift.eq {s : C × C} {q r : ArcOrbit C G} (h : IsLift s q) (h' : IsLift s r) : q = r :=
  Subtype.ext (h.symm.trans h')

/-- Every arc has a lift. -/
theorem exists_isLift (q : ArcOrbit C G) : ∃ s : C × C, IsLift s q := by
  obtain ⟨t, ht, -⟩ := q.2
  induction t using Sym2.ind with
  | _ x y => exact ⟨(x, y), ht⟩

/-- Translates of a lift are lifts. -/
theorem IsLift.smul {s : C × C} {q : ArcOrbit C G} (h : IsLift s q) (g : G) :
    IsLift (g • s) q :=
  (Quotient.sound (s := pairSetoid C G) ⟨g⁻¹, by
    rw [← map_smul_pair, map_smul_map_smul]; simp⟩).trans h

/-- A lift with ends exchanged is a lift. -/
theorem IsLift.congr {s t : C × C} {q : ArcOrbit C G} (h : IsLift s q) (e : SamePair t s) :
    IsLift t q := by
  rwa [IsLift, (e : s(t.1, t.2) = _)]

/-- Two lifts of one arc are translates up to the order of their ends. -/
theorem IsLift.exists_smul {s t : C × C} {q : ArcOrbit C G} (h : IsLift s q) (h' : IsLift t q) :
    ∃ g : G, SamePair t (g • s) ∧ (t = g • s ∨ t = (g • s).swap) := by
  obtain ⟨g, hg⟩ := Quotient.exact (h.trans h'.symm)
  rw [map_smul_pair] at hg
  refine ⟨g, hg.symm, ?_⟩
  rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl (Prod.ext e1.symm e2.symm)
  · exact Or.inr (Prod.ext e2.symm e1.symm)

variable [IsFareyAction G C]

/-- A lift of an arc is simple. -/
theorem IsLift.isSimplePair {s : C × C} {q : ArcOrbit C G} (h : IsLift s q) :
    IsSimplePair G s(s.1, s.2) := by
  obtain ⟨t, ht, -, hs⟩ := q.2
  obtain ⟨g, hg⟩ := Quotient.exact (ht.trans h.symm)
  exact hg ▸ hs.map g

/-- Arcs are compatible exactly when their lifts miss each other. -/
theorem compatible_iff_miss {s t : C × C} {q r : ArcOrbit C G} (hs : IsLift s q)
    (ht : IsLift t r) : ArcOrbit.Compatible q r ↔ Miss G s t := by
  refine ⟨fun h g => h _ _ hs (ht.smul g), fun h x y hx hy => ?_⟩
  obtain ⟨g, rfl⟩ := Quotient.exact (hs.trans hx.symm)
  obtain ⟨k, rfl⟩ := Quotient.exact (ht.trans hy.symm)
  rw [← crosses_map_smul_iff g⁻¹, map_smul_map_smul, map_smul_map_smul, inv_mul_cancel]
  intro hc
  refine h (g⁻¹ * k) ?_
  rw [map_smul_pair, map_smul_pair, one_smul] at hc
  exact hc

namespace Placement

variable (P : Placement G C)

/-- A unicorn lift for translates gives one for the chords. -/
theorem Unicorn.of_smul {P : Placement G C} {a b : C × C} {g k h : G}
    (hu : P.Unicorn (g • a) (k • b) h) : P.Unicorn a b (g⁻¹ * h * k) := by
  have hcr : Cr a ((g⁻¹ * h * k) • b) := by
    rw [mul_smul, mul_smul]
    exact cr_smul_left_iff.1 hu.1
  refine ⟨hcr, fun x hx hlt hlt' => hu.2 (g * x * k⁻¹) ?_ ?_ ?_⟩
  · rw [smul_smul, inv_mul_cancel_right, mul_smul]
    exact (cr_smul_iff g).2 hx
  · rw [← P.pos_lt_pos_smul_iff g] at hlt
    simpa [smul_smul, mul_assoc] using hlt
  · rw [← P.pos_lt_pos_smul_iff g] at hlt'
    simpa [smul_smul, mul_assoc] using hlt'

/-- Unicorn paths do not depend on the lifts. -/
theorem OnPath.of_smul {P : Placement G C} {a b x : C × C} {g k : G}
    (hx : P.OnPath (g • a) (k • b) x) : P.OnPath a b x := by
  obtain ⟨m, hx | hx | ⟨h, hu, hx⟩⟩ := hx
  · refine ⟨g⁻¹ * m, Or.inl ?_⟩
    simpa [SamePair, smul_smul] using samePair_smul g⁻¹ hx
  · refine ⟨k⁻¹ * m, Or.inr (Or.inl ?_)⟩
    simpa [SamePair, smul_smul] using samePair_smul k⁻¹ hx
  · refine ⟨g⁻¹ * m, Or.inr (Or.inr ⟨_, hu.of_smul, ?_⟩)⟩
    simpa [SamePair, smul_smul, mul_assoc] using samePair_smul g⁻¹ hx

/-- The arcs on the four unicorn paths between two arcs. -/
def unicornSet (q r : ArcOrbit C G) : Set (ArcOrbit C G) :=
  {f | ∃ s t x, IsLift s q ∧ IsLift t r ∧ IsLift x f ∧ P.OnPath s t x}

variable {P} {q r f : ArcOrbit C G}

/-- The union of the unicorn paths is finite when crossings are. -/
theorem unicornSet_finite (hfin : ∀ s t : C × C, IsSimplePair G s(s.1, s.2) →
      IsSimplePair G s(t.1, t.2) → {g : G | Cr s (g • t)}.Finite) :
    (P.unicornSet q r).Finite := by
  classical
  obtain ⟨s, hs⟩ := exists_isLift q
  obtain ⟨t, ht⟩ := exists_isLift r
  have main : ∀ u v : C × C, IsSimplePair G s(u.1, u.2) → IsSimplePair G s(v.1, v.2) →
      {f : ArcOrbit C G | ∃ x, IsLift x f ∧ P.OnPath u v x}.Finite := by
    intro u v hu hv
    have hi : ((fun f : ArcOrbit C G => f.1) '' {f | ∃ x, IsLift x f ∧ P.OnPath u v x}).Finite := by
      refine (((hfin u v hu hv).image fun h => Quotient.mk (pairSetoid C G)
        s((corner u (h • v)).1, (corner u (h • v)).2)).union
        (Set.toFinite {Quotient.mk (pairSetoid C G) s(u.1, u.2),
          Quotient.mk (pairSetoid C G) s(v.1, v.2)})).subset ?_
      rintro _ ⟨f, ⟨x, hx, g, he⟩, rfl⟩
      have hx' := (hx.smul g).symm
      rcases he with e | e | ⟨h, huv, e⟩
      · exact Or.inr (Or.inl (hx'.trans (congrArg _ e)))
      · exact Or.inr (Or.inr (hx'.trans (congrArg _ e)))
      · exact Or.inl ⟨h, huv.1, ((congrArg _ e).symm.trans hx'.symm)⟩
    exact hi.of_finite_image Subtype.val_injective.injOn
  have h1 := hs.isSimplePair
  have h2 := ht.isSimplePair
  have h1' : IsSimplePair G s((s.swap).1, (s.swap).2) := by
    rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]; exact h1
  have h2' : IsSimplePair G s((t.swap).1, (t.swap).2) := by
    rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]; exact h2
  refine ((main s t h1 h2).union ((main s t.swap h1 h2').union
    ((main s.swap t h1' h2).union (main s.swap t.swap h1' h2')))).subset ?_
  rintro f ⟨u, v, x, hu, hv, hx, hp⟩
  obtain ⟨g, -, hg⟩ := hs.exists_smul hu
  obtain ⟨k, -, hk⟩ := ht.exists_smul hv
  rcases hg with rfl | rfl <;> rcases hk with rfl | rfl <;>
    (try simp only [Prod.smul_swap] at hp)
  · exact Or.inl ⟨x, hx, hp.of_smul⟩
  · exact Or.inr (Or.inl ⟨x, hx, hp.of_smul⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, hx, hp.of_smul⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, hx, hp.of_smul⟩))

omit [IsFareyAction G C] in
/-- A chord equal to a translate of the first chord lifts the first arc. -/
theorem isLift_of_onPath_left {s x : C × C} {g : G} (hs : IsLift s q) (hx : IsLift x f)
    (e : SamePair (g • x) s) : f = q :=
  (hx.smul g).eq (hs.congr e)

omit [IsFareyAction G C] in
/-- The first arc is in the unicorn set. -/
theorem left_mem_unicornSet : q ∈ P.unicornSet q r := by
  obtain ⟨s, hs⟩ := exists_isLift q
  obtain ⟨t, ht⟩ := exists_isLift r
  exact ⟨s, t, s, hs, ht, hs, onPath_left _ _⟩

omit [IsFareyAction G C] in
/-- The second arc is in the unicorn set. -/
theorem right_mem_unicornSet : r ∈ P.unicornSet q r := by
  obtain ⟨s, hs⟩ := exists_isLift q
  obtain ⟨t, ht⟩ := exists_isLift r
  exact ⟨s, t, t, hs, ht, ht, onPath_right _ _⟩

/-- Compatible arcs have no other arcs between them. -/
theorem unicornSet_subset_pair (h : ArcOrbit.Compatible q r) (hf : f ∈ P.unicornSet q r) :
    f = q ∨ f = r := by
  obtain ⟨s, t, x, hs, ht, hx, g, e | e | ⟨k, hu, -⟩⟩ := hf
  · exact Or.inl (isLift_of_onPath_left hs hx e)
  · exact Or.inr (isLift_of_onPath_left ht hx e)
  · exact absurd hu.1 ((compatible_iff_miss hs ht).1 h k)

variable (hinner : ∀ a b : C, a ≠ b → IsInnerPair s(a, b))
include hinner

omit [IsFareyAction G C] in
omit [IsFareyAction G C] in
/-- A simple pair is a lift of an arc. -/
theorem exists_isLift_eq {x : C × C} (hx : IsSimplePair G s(x.1, x.2)) :
    ∃ f : ArcOrbit C G, IsLift x f :=
  ⟨ArcOrbit.mk _ (hinner x.1 x.2 (by simpa using hx.1)) hx, rfl⟩

/-- Every chord on a path lifts an arc. -/
theorem exists_isLift_onPath {s t x : C × C} (hs : IsSimplePair G s(s.1, s.2))
    (ht : IsSimplePair G s(t.1, t.2)) (hp : P.OnPath s t x) : ∃ f : ArcOrbit C G, IsLift x f := by
  obtain ⟨g, he⟩ := hp
  obtain ⟨y, hy, e⟩ : ∃ y : C × C, IsSimplePair G s(y.1, y.2) ∧ SamePair (g • x) y := by
    rcases he with e | e | ⟨h, hu, e⟩
    exacts [⟨s, hs, e⟩, ⟨t, ht, e⟩, ⟨_, hu.isSimplePair hs ht, e⟩]
  obtain ⟨f, hf⟩ := exists_isLift_eq hinner hy
  exact ⟨f, by simpa using (hf.congr e).smul g⁻¹⟩

variable (hfin : ∀ s t : C × C, IsSimplePair G s(s.1, s.2) →
  IsSimplePair G s(t.1, t.2) → {g : G | Cr s (g • t)}.Finite)
include hfin

/-- **Triangles are one-slim.** -/
theorem exists_compatible_mem_unicornSet (hf : f ∈ P.unicornSet q r) (e : ArcOrbit C G) :
    ∃ y, (y ∈ P.unicornSet q e ∨ y ∈ P.unicornSet e r) ∧ ArcOrbit.Compatible f y := by
  obtain ⟨s, t, x, hs, ht, hx, g, he⟩ := hf
  obtain ⟨u, hu⟩ := exists_isLift e
  rcases he with he | he | ⟨h, hh, he⟩
  · exact ⟨q, Or.inl left_mem_unicornSet, isLift_of_onPath_left hs hx he ▸ ArcOrbit.compatible_self q⟩
  · exact ⟨r, Or.inr right_mem_unicornSet, isLift_of_onPath_left ht hx he ▸ ArcOrbit.compatible_self r⟩
  · have hxl : IsLift (corner s (h • t)) f := (hx.smul g).congr he.symm
    by_cases het : ∃ n : G, SamePair u (n • t)
    · obtain ⟨n, hn⟩ := het
      obtain rfl := hu.eq ((ht.smul n).congr hn)
      exact ⟨f, Or.inl ⟨s, t, _, hs, ht, hxl, hh.onPath⟩, ArcOrbit.compatible_self f⟩
    by_cases heq : ∃ n : G, SamePair u (n • s)
    · obtain ⟨n, hn⟩ := heq
      obtain rfl := hu.eq ((hs.smul n).congr hn)
      exact ⟨f, Or.inr ⟨s, t, _, hs, ht, hxl, hh.onPath⟩, ArcOrbit.compatible_self f⟩
    obtain ⟨y, hy, hm⟩ := exists_miss_onPath hs.isSimplePair ht.isSimplePair
      (not_exists.1 het) (not_exists.1 heq) (hfin _ _ hu.isSimplePair hs.isSimplePair)
      (hfin _ _ hu.isSimplePair ht.isSimplePair) hh
    rcases hy with hy | hy
    · obtain ⟨y', hy'⟩ := exists_isLift_onPath hinner hs.isSimplePair hu.isSimplePair hy
      exact ⟨y', Or.inl ⟨s, u, y, hs, hu, hy', hy⟩, (compatible_iff_miss hxl hy').2 hm⟩
    · obtain ⟨y', hy'⟩ := exists_isLift_onPath hinner hu.isSimplePair ht.isSimplePair hy
      exact ⟨y', Or.inr ⟨u, t, y, hu, ht, hy', hy⟩, (compatible_iff_miss hxl hy').2 hm⟩

/-- **Triangles have centres.** -/
theorem exists_centre_mem_unicornSet (q r e : ArcOrbit C G) :
    ∃ x ∈ P.unicornSet q r, ∃ y ∈ P.unicornSet q e, ∃ z ∈ P.unicornSet r e,
      ArcOrbit.Compatible x y ∧ ArcOrbit.Compatible x z := by
  obtain ⟨a, ha⟩ := exists_isLift q
  obtain ⟨b, hb⟩ := exists_isLift r
  obtain ⟨d, hd⟩ := exists_isLift e
  have sa := ha.isSimplePair
  have sb := hb.isSimplePair
  have sd := hd.isSimplePair
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz⟩ :=
    exists_centre (P := P) sa sb (hfin _ _ sd sa) (hfin _ _ sd sb) (hfin _ _ sa sb)
  obtain ⟨x', hx'⟩ := exists_isLift_onPath hinner sa sb hx
  obtain ⟨y', hy'⟩ := exists_isLift_onPath hinner sa sd hy
  obtain ⟨z', hz'⟩ := exists_isLift_onPath hinner sb sd hz
  exact ⟨x', ⟨a, b, x, ha, hb, hx', hx⟩, y', ⟨a, d, y, ha, hd, hy', hy⟩, z',
    ⟨b, d, z, hb, hd, hz', hz⟩, (compatible_iff_miss hx' hy').2 hxy,
    (compatible_iff_miss hx' hz').2 hxz⟩

/-- The next arc towards the first: it misses the second and crosses the first less often. -/
private theorem exists_shorter {s t : C × C} {q r : ArcOrbit C G} (hs : IsLift s q)
    (ht : IsLift t r) (hn : ¬ Miss G s t) : ∃ (h : G) (c : ArcOrbit C G),
      P.IsFirst s t h ∧ IsLift (corner (h • t) s) c ∧ ArcOrbit.Compatible c r ∧
        crossCount G s (corner (h • t) s) < crossCount G s t := by
  have hne : ∃ g : G, Cr s (g • t) := by simpa [Miss, not_forall] using hn
  obtain ⟨h, hh⟩ := P.exists_isFirst (hfin _ _ hs.isSimplePair ht.isSimplePair) hne
  obtain ⟨c, hc⟩ := exists_isLift_eq hinner (hh.unicorn.isSimplePair hs.isSimplePair ht.isSimplePair)
  have hcl : IsLift (corner (h • t) s) c := hc.congr Sym2.eq_swap
  refine ⟨h, c, hh, hcl, (compatible_iff_miss hc ht).2 fun k => hh.not_cr ht.isSimplePair k, ?_⟩
  have := hh.crossCount_lt hs.isSimplePair (hfin _ _ hs.isSimplePair ht.isSimplePair)
  refine lt_of_eq_of_lt ?_ this
  simp only [crossCount, Cr, Prod.smul_fst, Prod.smul_snd]
  simp_rw [Sym2.eq_swap (a := _ • h • t.1)]

omit hinner hfin in
/-- The subpath from one side. -/
private theorem exists_subpath_step {s t x : C × C} {h : G} {q r c : ArcOrbit C G}
    (hs : IsLift s q) (ht : IsLift t r) (hx : IsLift x f) (hp : P.OnPath s t x)
    (hh : P.IsFirst s t h) (hc : IsLift (corner (h • t) s) c) :
    P.OnPath s (corner (h • t) s) x ∨ f = r ∨ ArcOrbit.Compatible f r ∨
      ArcOrbit.Compatible f c := by
  obtain ⟨g, e | e | ⟨j, hj, e⟩⟩ := hp
  · exact Or.inl ⟨g, Or.inl e⟩
  · exact Or.inr (Or.inl (isLift_of_onPath_left ht hx e))
  · have hfl : IsLift (corner s (j • t)) f := (hx.smul g).congr e.symm
    rcases eq_or_ne j h with rfl | hjh
    · exact Or.inr (Or.inr (Or.inl ((compatible_iff_miss hfl ht).2
        fun k => hh.not_cr ht.isSimplePair k)))
    rcases Unicorn.subpath hs.isSimplePair ht.isSimplePair hj hh hjh with ⟨k1, k2⟩ | ⟨-, k2⟩
    · refine Or.inl ⟨g, Or.inr (Or.inr ⟨_, k1, e.trans ?_⟩)⟩
      show s(s.1, (j • t).1) = s(s.1, (j * h⁻¹) • (corner (h • t) s).1)
      rw [k2]
    · exact Or.inr (Or.inr (Or.inr ((compatible_iff_miss hfl hc).2 k2)))

variable (D : ArcOrbit C G → ArcOrbit C G → ℕ) (hDself : ∀ x, D x x = 0)
  (hDadj : ∀ x y, ArcOrbit.Compatible x y → D x y ≤ 1)
  (hDtri : ∀ x y z, D x z ≤ D x y + D y z)
include hDself hDadj hDtri

/-- **Unicorn paths contain the subpaths needed for hyperbolicity.** An arc of a path lies on a
path between an end and an arc of the same path at distance `K`, or the end itself when this is
nearer. -/
theorem exists_subpath {K : ℕ} (hK : 2 ≤ K) (hf : f ∈ P.unicornSet q r) :
    ∃ q' r', f ∈ P.unicornSet q' r' ∧
      ((q' = q ∧ D f q ≤ K) ∨ (q' ∈ P.unicornSet q r ∧ D f q' = K)) ∧
      ((r' = r ∧ D f r ≤ K) ∨ (r' ∈ P.unicornSet q r ∧ D f r' = K)) := by
  obtain ⟨s, t, x, hs, ht, hx, hp⟩ := hf
  suffices ∃ q' r', f ∈ P.unicornSet q' r' ∧
      ((q' = q ∧ D f q ≤ K) ∨ (D f q' = K ∧ ∃ y, IsLift y q' ∧ P.OnPath s t y)) ∧
      ((r' = r ∧ D f r ≤ K) ∨ (D f r' = K ∧ ∃ y, IsLift y r' ∧ P.OnPath s t y)) by
    obtain ⟨q', r', h1, h2, h3⟩ := this
    exact ⟨q', r', h1, h2.imp_right fun ⟨d, y, hy, hp⟩ => ⟨⟨s, t, y, hs, ht, hy, hp⟩, d⟩,
      h3.imp_right fun ⟨d, y, hy, hp⟩ => ⟨⟨s, t, y, hs, ht, hy, hp⟩, d⟩⟩
  induction hN : crossCount G s t using Nat.strong_induction_on generalizing q r s t with
  | _ N ih =>
  subst hN
  by_cases hbad : D f q ≤ K ∧ D f r ≤ K
  · exact ⟨q, r, ⟨s, t, x, hs, ht, hx, hp⟩, Or.inl ⟨rfl, hbad.1⟩, Or.inl ⟨rfl, hbad.2⟩⟩
  -- shorten at an end which is too far
  have step : ∀ (s t : C × C) (q r : ArcOrbit C G), IsLift s q → IsLift t r → P.OnPath s t x →
      K < D f r → ∃ (t' : C × C) (r' : ArcOrbit C G), IsLift t' r' ∧ P.OnPath s t' x ∧
        K ≤ D f r' ∧ crossCount G s t' < crossCount G s t ∧
        ∀ y, P.OnPath s t' y → P.OnPath s t y := by
    intro s t q r hs ht hp hr
    by_cases hm : Miss G s t
    · rcases unicornSet_subset_pair ((compatible_iff_miss hs ht).2 hm)
        (⟨s, t, x, hs, ht, hx, hp⟩ : f ∈ P.unicornSet q r) with rfl | rfl
      · have := hDadj _ _ ((compatible_iff_miss hs ht).2 hm)
        omega
      · rw [hDself] at hr; omega
    obtain ⟨h, c, hh, hc, hcr, hlt⟩ := exists_shorter (P := P) hinner hfin hs ht hm
    have hd := (hDtri f c r).trans (Nat.add_le_add_left (hDadj _ _ hcr) _)
    rcases exists_subpath_step hs ht hx hp hh hc with k | rfl | k | k
    · exact ⟨_, c, hc, k, by omega, hlt,
        fun y hy => hy.of_corner hh hs.isSimplePair ht.isSimplePair⟩
    · rw [hDself] at hr; omega
    · have := hDadj _ _ k; omega
    · have := hDadj _ _ k; omega
  rcases not_and_or.1 hbad with hq | hr
  · obtain ⟨s', q₁, hs', hp', hd, hlt, hsub⟩ := step t s r q ht hs hp.symm (not_le.1 hq)
    rw [crossCount_comm t s', crossCount_comm t s] at hlt
    have key : ∀ y, P.OnPath s' t y → P.OnPath s t y := fun y hy => (hsub y hy.symm).symm
    obtain ⟨q', r', h1, h2, h3⟩ := ih _ hlt s' t hs' ht hp'.symm rfl
    refine ⟨q', r', h1, Or.inr ?_, h3.imp_right fun ⟨d, y, hy, hp⟩ => ⟨d, y, hy, key y hp⟩⟩
    rcases h2 with ⟨rfl, h2⟩ | ⟨d, y, hy, hp⟩
    · exact ⟨le_antisymm h2 hd, s', hs', key s' (onPath_left _ _)⟩
    · exact ⟨d, y, hy, key y hp⟩
  · obtain ⟨t', r₁, ht', hp', hd, hlt, hsub⟩ := step s t q r hs ht hp (not_le.1 hr)
    obtain ⟨q', r', h1, h2, h3⟩ := ih _ hlt s t' hs ht' hp' rfl
    refine ⟨q', r', h1, h2.imp_right fun ⟨d, y, hy, hp⟩ => ⟨d, y, hy, hsub y hp⟩, Or.inr ?_⟩
    rcases h3 with ⟨rfl, h3⟩ | ⟨d, y, hy, hp⟩
    · exact ⟨le_antisymm h3 hd, t', ht', hsub t' (onPath_right _ _)⟩
    · exact ⟨d, y, hy, hsub y hp⟩

omit hDself hDadj hDtri in
/-- **The arc graph is connected.** -/
theorem arcGraph_connected [Nonempty (ArcOrbit C G)] (P : Placement G C) :
    (arcGraph G C).Connected := by
  refine ⟨fun q r => ?_⟩
  obtain ⟨s, hs⟩ := exists_isLift q
  obtain ⟨t, ht⟩ := exists_isLift r
  induction hN : crossCount G s t using Nat.strong_induction_on generalizing r t with
  | _ N ih =>
  subst hN
  have adj : ∀ x y : ArcOrbit C G, ArcOrbit.Compatible x y → (arcGraph G C).Reachable x y :=
    fun x y h => by
      by_cases e : x = y
      · exact e ▸ SimpleGraph.Reachable.refl x
      · exact SimpleGraph.Adj.reachable ⟨e, Or.inl h⟩
  by_cases hm : Miss G s t
  · exact adj _ _ ((compatible_iff_miss hs ht).2 hm)
  obtain ⟨h, c, -, hc, hcr, hlt⟩ := exists_shorter (P := P) hinner hfin hs ht hm
  exact (ih _ hlt c _ hc rfl).trans (adj _ _ hcr)

end Placement

end FareySet
