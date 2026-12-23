/-
Counted polygons at the extra point are bands.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Bands

/-!
# Developing a counted polygon

A counted polygon with one label, or with the labels `1, 2, 3`, has no bigons, so from its
triangles on it grows row by row along the rays by squares.  Without three corners at a crossing
all its strips go on together; a strip cannot run back to the extra point, so they stop in one row
and the polygon is a band.

## Main statements

* `BorderedFloer.CodeGluing.exists_isBand`: a counted polygon with such labels is a band.
* `BorderedFloer.CodeGluing.labelCount_eq_band`: their count is zero or one.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S : Finset (Fin m × ZMod 4)}
  {x y : Finset (Fin m)} {J : Finset (ZMod 4)} {H : ℕ}

/-- A ray that returns does so by the end opposite its start. -/
theorem ray_return (h : IsLoopCode p₀ edge low P) {k : ZMod 4} {i : ℕ}
    (hc : IsClear p₀ edge k i) (hret : (ray p₀ edge k (i + 1)).1 = p₀) :
    ray p₀ edge k (i + 1) = (p₀, k + 2) := by
  have hne := hc i le_rfl
  obtain ⟨hend, hlow⟩ := ray_loop h hc (le_refl i)
  have ha : IsAlphaEnd p₀ (oppEnd (ray p₀ edge k i)) := by
    have key : ∀ j : ZMod 4, j = 0 ∨ j = 2 → j + 2 = 0 ∨ j + 2 = 2 := by decide
    exact Or.inr (key _ hend)
  have hl : endLoop (ray p₀ edge k (i + 1)).2 = endLoop k := by
    have hl : alphaLabel p₀ low (ray p₀ edge k (i + 1)) =
        alphaLabel p₀ low (oppEnd (ray p₀ edge k i)) :=
      (congrArg _ (ray_succ k i)).trans (h.alphaLabel_edge _ ha)
    unfold alphaLabel at hl
    rw [if_pos hret, if_neg (show (oppEnd (ray p₀ edge k i)).1 ≠ p₀ from hne)] at hl
    exact Sum.inr_injective (hl.trans hlow)
  have key : ∀ r k : ZMod 4, endLoop r = endLoop k → r = k ∨ r = k + 2 := by decide
  refine Prod.ext hret ((key _ _ hl).resolve_left fun he => ?_)
  have heq : edge (oppEnd (ray p₀ edge k i)) = (p₀, k) :=
    (ray_succ k i).symm.trans (Prod.ext hret he)
  refine ray_ne_oppEnd h (k := k) (i := 0) (d := i) ?_
  have := congrArg edge heq
  rw [h.edge_edge] at this
  rw [Nat.zero_add, ← oppEnd_oppEnd (ray p₀ edge k i), this]
  rfl

/-- Some ray end is at the extra point: a ray always returns. -/
theorem exists_not_isClear (h : IsLoopCode p₀ edge low P) (k : ZMod 4) :
    ∃ i, ¬IsClear p₀ edge k i := by
  let f := fun d => edge (oppEnd d)
  have hf : Injective f := fun a b e => by
    have := congrArg edge e
    simp only [f, h.edge_edge] at this
    rw [← oppEnd_oppEnd a, this, oppEnd_oppEnd]
  have hper := hf.mem_periodicPts (edge (p₀, k))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (minimalPeriod_pos_of_mem_periodicPts hper)
  refine ⟨n, fun hc => hc n le_rfl ?_⟩
  have he : f^[n + 1] (edge (p₀, k)) = edge (p₀, k) := by
    rw [show n + 1 = minimalPeriod f (edge (p₀, k)) by omega]
    exact isPeriodicPt_minimalPeriod _ _
  rw [iterate_succ_apply'] at he
  have := congrArg edge he
  simp only [f, h.edge_edge] at this
  exact congrArg Prod.fst this

/-- A counted polygon with labels has no bigon. -/
theorem bigonCorners_eq_empty_of_counted (h : IsLoopCode p₀ edge low P)
    (hS : IsFaceUnion edge P S) (hc : IsCountedPolygon p₀ edge S x y)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (hne : pointLabels p₀ S ≠ ∅) : bigonCorners edge S = ∅ := by
  obtain ⟨hloc, hdisc, ht⟩ := (isCountedPolygon_iff h hS).1 hc
  rw [if_neg hne] at ht
  have hχ := ((isEmbeddedDisc_iff h.edge_edge hS.1).1 hdisc).1
  have he := euler_half h hS hloc hx hy
  rw [if_neg hne, ends] at he
  exact Finset.card_eq_zero.1 (by omega)

/-- **A track inside a polygon without bigons goes on while its square is there.** -/
theorem IsTrack.extend (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (hb : bigonCorners edge S = ∅) {j : ZMod 4} {i : ℕ} (ht : IsTrack p₀ edge j i)
    (hd : oppEnd (ray p₀ edge j i) ∈ S) : IsTrack p₀ edge j (i + 1) := by
  have hback := ht.faceNext_back h le_rfl
  have hfirst := (IsBand.faceNext_row h (j := j) i).2.1
  generalize hdd : oppEnd (ray p₀ edge j i) = d at hd hback hfirst
  have hd₀ : d.1 ≠ p₀ := by rw [← hdd]; exact ht.clear_left i le_rfl
  have hv₀ : (ray p₀ edge (j + 1) i).1 ≠ p₀ := ht.clear_right i le_rfl
  have hper := isPeriodicPt_minimalPeriod (faceNext edge) d
  rw [← FloerAnalysis.CodeDarts.card_faceOf h.edge_edge d] at hper
  have hcorner : ∀ n, (faceNext edge)^[n] d ∈ faceOf edge d := fun n =>
    (mem_faceOf_iff h.edge_edge).2 ⟨n, rfl⟩
  have hnext : ∀ {a : Fin m × ZMod 4}, faceNext edge a =
      ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1) →
        a = ray p₀ edge (j + 1) (i + 1) := fun {a} ha => by
    rw [ray_succ, ← h.edge_edge a, edge_eq_of_faceNext_eq ha]
    refine congrArg edge (Prod.ext rfl ?_)
    show (ray p₀ edge (j + 1) i).2 + 1 + 1 = (ray p₀ edge (j + 1) i).2 + 2
    ring
  rcases h.face_cases hS hd with ⟨h3, h1⟩ | ⟨h0, h2 | h4⟩
  · -- a triangle would bring both rays back to the extra point by their first ends
    rw [h3] at hper
    have hn : faceNext edge (nearCorner (ray p₀ edge j (i + 1))) =
        ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1) := by
      refine faceNext_injective h.edge_edge ?_
      rw [hback, ← hfirst]
      exact hper
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
    have hm : e ∈ (faceOf edge d).filter fun e => e.1 = p₀ := he ▸ Finset.mem_singleton_self e
    obtain ⟨hm, hep⟩ := Finset.mem_filter.1 hm
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff h.edge_edge).1 hm
    rw [← hper.iterate_mod_apply] at hep
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with hn3 | hn3 | hn3 <;> rw [hn3] at hep
    · exact absurd hep hd₀
    · rw [iterate_one, hfirst] at hep
      have hl := ray_return h ht.clear_left hep
      have hr' := hnext hn
      have hr := ray_return h ht.clear_right (by rw [← hr']; exact hep)
      rw [← hr', nearCorner, hl] at hr
      have key : ∀ j : ZMod 4, j + 2 - 1 ≠ j + 1 + 2 := by decide
      exact absurd (congrArg Prod.snd hr) (key j)
    · rw [iterate_succ_apply, iterate_one, hfirst, hn] at hep
      exact absurd hep hv₀
  · have hm : d ∈ bigonCorners edge S :=
      Finset.mem_filter.2 ⟨hd, (faceNext_faceNext_eq_iff h.edge_edge d).2 (Or.inr h2)⟩
    rw [hb] at hm
    exact absurd hm (Finset.notMem_empty d)
  · rw [h4] at hper
    have hord : ∀ a ∈ faceOf edge d, a.1 ≠ p₀ := fun a ha hap =>
      Finset.notMem_empty a (Finset.card_eq_zero.1 h0 ▸ Finset.mem_filter.2 ⟨ha, hap⟩)
    have hn : faceNext edge (faceNext edge (nearCorner (ray p₀ edge j (i + 1)))) =
        ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1) := by
      refine faceNext_injective h.edge_edge ?_
      rw [hback, ← hfirst]
      exact hper
    have hrow := hnext hn
    have hne₁ : (ray p₀ edge j (i + 1)).1 ≠ p₀ := fun e => hord _ (hcorner 1) (by
      rw [iterate_one, hfirst]; exact e)
    have hne₂ : (ray p₀ edge (j + 1) (i + 1)).1 ≠ p₀ := fun e => hord _ (hcorner 2) (by
      rw [iterate_succ_apply, iterate_one, hfirst, hrow]; exact e)
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩ <;>
      rcases Nat.of_le_succ hl with hl | rfl
    exacts [ht.clear_left l hl, hne₁, ht.clear_right l hl, hne₂, ht.row l hl, hrow]

/-- The local rules at a crossing of a band. -/
theorem corner_rules : ∀ T : Finset (ZMod 4), T.card ≠ 3 →
    (∀ j ∈ T, j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) → ∀ r : ZMod 4,
    (r - 1 ∈ T → r ∈ T → (r + 2 ∈ T ↔ r + 1 ∈ T)) ∧
    (r - 1 ∈ T → r ∉ T → r + 1 ∉ T) ∧
    (r ∈ T → r - 1 ∉ T → r + 2 ∉ T) := by decide

/-- What a difference of two indicators tells. -/
theorem indicator_sub_cases (a b : Prop) [Decidable a] [Decidable b] :
    (((if b then 1 else 0) - (if a then 1 else 0) : ℤ) = 1 → b ∧ ¬a) ∧
      (((if b then 1 else 0) - (if a then 1 else 0) : ℤ) = -1 → a ∧ ¬b) ∧
      (((if b then 1 else 0) - (if a then 1 else 0) : ℤ) = 0 → (a ↔ b)) := by
  by_cases a <;> by_cases b <;> simp [*]

/-- **A counted polygon with one label or with `1, 2, 3` is a band between its generators.** -/
theorem exists_isBand (h : IsLoopCode p₀ edge low P) (hJ : IsRun J) (hS : IsFaceUnion edge P S)
    (hc : IsCountedPolygon p₀ edge S x y) (hx : IsBorderedGenerator p₀ low up x)
    (hy : IsBorderedGenerator p₀ low up y) (hlab : pointLabels p₀ S = J) :
    ∃ H, IsBand p₀ edge P J H ∧ BandEnds p₀ edge J H x y ∧ S = bandSet p₀ edge J H := by
  obtain ⟨hloc, hdisc, -⟩ := (isCountedPolygon_iff h hS).1 hc
  have hne : pointLabels p₀ S ≠ ∅ := by
    rw [hlab]
    rcases hJ with rfl | rfl | rfl | rfl <;> decide
  have hbig := bigonCorners_eq_empty_of_counted h hS hc hx hy hne
  have hmemJ : ∀ c, (p₀, c) ∈ S ↔ c ∈ J := fun c => by simp [← hlab, pointLabels]
  have hrules : ∀ d : Fin m × ZMod 4, d.1 ≠ p₀ →
      ((d.1, d.2 - 1) ∈ S → d ∈ S → (oppEnd d ∈ S ↔ (d.1, d.2 + 1) ∈ S)) ∧
      ((d.1, d.2 - 1) ∈ S → d ∉ S → (d.1, d.2 + 1) ∉ S) ∧
      (d ∈ S → (d.1, d.2 - 1) ∉ S → oppEnd d ∉ S) := fun d hd => by
    have hopp : ∀ c ∈ univ.filter fun c => (d.1, c) ∈ S,
        c + 2 ∈ (univ.filter fun c => (d.1, c) ∈ S) →
          c + 1 ∈ (univ.filter fun c => (d.1, c) ∈ S) ∨
            c + 3 ∈ (univ.filter fun c => (d.1, c) ∈ S) := fun c u v => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at u v ⊢
      exact hloc.opposite d.1 c hd u v
    simpa [oppEnd] using corner_rules _ (hloc.three d.1 hd) hopp d.2
  -- the corners of the strips up to a row, and the equality of their squares there
  let Strips := fun i => ∀ j ∈ J, IsTrack p₀ edge j i ∧ nearCorner (ray p₀ edge j i) ∈ S ∧
    ray p₀ edge (j + 1) i ∈ S
  let More := fun i => ∀ j ∈ J, oppEnd (ray p₀ edge j i) ∈ S
  have hfar : ∀ i, Strips i → ∀ j ∈ J, (((ray p₀ edge (j + 1) i).1,
      (ray p₀ edge (j + 1) i).2 + 1) ∈ S ↔ oppEnd (ray p₀ edge j i) ∈ S) := fun i hi j hj => by
    rw [← hS.1, (hi j hj).1.faceNext_back h le_rfl]
  have hall : ∀ i, Strips i → ∀ j ∈ J, oppEnd (ray p₀ edge j i) ∈ S → More i := by
    intro i hi j hj hd
    have hstep : ∀ l, l ∈ J → l + 1 ∈ J →
        (oppEnd (ray p₀ edge l i) ∈ S ↔ oppEnd (ray p₀ edge (l + 1) i) ∈ S) := fun l hl hl' =>
      (hfar i hi l hl).symm.trans
        ((hrules _ ((hi _ hl').1.clear_left i le_rfl)).1 (hi _ hl').2.1 (hi l hl).2.2).symm
    rcases hJ with rfl | rfl | rfl | rfl
    · intro l hl; rw [Finset.mem_singleton] at hl hj; rwa [hl, ← hj]
    · intro l hl; rw [Finset.mem_singleton] at hl hj; rwa [hl, ← hj]
    · intro l hl; rw [Finset.mem_singleton] at hl hj; rwa [hl, ← hj]
    · have h12 := hstep 1 (by decide) (by decide)
      have h23 := hstep 2 (by decide) (by decide)
      have e2 : (1 : ZMod 4) + 1 = 2 := by decide
      have e3 : (2 : ZMod 4) + 1 = 3 := by decide
      rw [e2] at h12
      rw [e3] at h23
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl hj
      rcases hj with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> simp_all
  have hgo : ∀ i, (∀ l < i, More l) → Strips i := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      obtain ⟨ha, hb, ht, -⟩ := h.triangle (hS.2 _ ((hmemJ j).2 hj))
      have hn : nearCorner (ray p₀ edge j 0) = faceNext edge (p₀, j) := rfl
      have hrow : faceNext edge (nearCorner (ray p₀ edge j 0)) = ray p₀ edge (j + 1) 0 := by
        refine faceNext_injective h.edge_edge ?_
        rw [(IsBand.faceNext_row h 0).2.2.1, hn]
        exact ht
      refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, ?_, ?_⟩
      · obtain rfl := Nat.le_zero.1 hl
        exact ha
      · obtain rfl := Nat.le_zero.1 hl
        rw [← hrow, hn]
        exact hb
      · obtain rfl := Nat.le_zero.1 hl
        exact hrow
      · rw [hn, hS.1]
        exact (hmemJ j).2 hj
      · rw [← hrow, hS.1, hn, hS.1]
        exact (hmemJ j).2 hj
    | succ i ih =>
      intro hm j hj
      have hd := hm i (Nat.lt_succ_self i) j hj
      have ht := (ih (fun l hl => hm l (Nat.lt_succ_of_lt hl)) j hj).1.extend h hS hbig hd
      have hn : nearCorner (ray p₀ edge j (i + 1)) ∈ S := by
        rw [← (IsBand.faceNext_row h (j := j) i).2.1, hS.1]
        exact hd
      refine ⟨ht, hn, ?_⟩
      rw [← ht.row _ le_rfl, hS.1]
      exact hn
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := Finset.nonempty_iff_ne_empty.2 (hlab ▸ hne)
  have hstop : ∃ i, ¬More i := by
    obtain ⟨N, hN⟩ := exists_not_isClear h j₀
    by_contra hcon
    exact hN (hgo N (fun l _ => not_not.1 fun hl => hcon ⟨l, hl⟩) j₀ hj₀).1.clear_left
  classical
  let H := Nat.find hstop
  have hH : ∀ i ≤ H, Strips i := fun i hi => hgo i fun l hl =>
    not_not.1 (Nat.find_min hstop (lt_of_lt_of_le hl hi))
  have hflag : ∀ i ≤ H, ∀ j ∈ J, (oppEnd (ray p₀ edge j i) ∈ S ↔ i < H) := fun i hi j hj =>
    ⟨fun hd => lt_of_le_of_ne hi fun e => Nat.find_spec hstop
      (show More H from e ▸ hall i (hH i hi) j hj hd),
      fun hlt => not_not.1 (Nat.find_min hstop hlt) j hj⟩
  have hband : IsBand p₀ edge P J H := ⟨hJ, fun j hj => (hH H le_rfl j hj).1,
    fun j hj => hS.2 _ ((hmemJ j).2 hj),
    fun j hj i hi => hS.2 _ ((hflag i hi.le j hj).2 hi)⟩
  -- nothing beyond the outer rays
  have hout₁ : ∀ k ∈ J, k - 1 ∉ J → ∀ i ≤ H, ray p₀ edge k i ∉ S := fun k hk hk' i => by
    induction i with
    | zero =>
      intro _ hm
      refine hk' ((hmemJ _).1 ?_)
      rwa [← hS.1, faceNext, show edge (ray p₀ edge k 0) = (p₀, k) from h.edge_edge _] at hm
    | succ i ih =>
      intro hi hm
      have hi' : i ≤ H := Nat.le_of_succ_le hi
      obtain ⟨htr, hn, -⟩ := hH i hi' k hk
      refine (hrules _ (htr.clear_left i le_rfl)).2.1 hn (ih hi') ?_
      rw [← hS.1, faceNext, edge_ray_succ h] at hm
      have key : ∀ r : ZMod 4, r + 2 - 1 = r + 1 := by decide
      simpa [oppEnd, key] using hm
  have hout₂ : ∀ k, k ∉ J → k - 1 ∈ J → ∀ i ≤ H, nearCorner (ray p₀ edge k i) ∉ S :=
    fun k hk hk' i => by
    induction i with
    | zero =>
      intro _ hm
      exact hk ((hmemJ _).1 ((hS.1 (p₀, k)).1 hm))
    | succ i ih =>
      intro hi hm
      have hi' : i ≤ H := Nat.le_of_succ_le hi
      obtain ⟨htr, -, hf⟩ := hH i hi' _ hk'
      have hc' := htr.clear_right i le_rfl
      rw [sub_add_cancel] at hf hc'
      refine (hrules _ hc').2.2 hf (ih hi') ?_
      rwa [← hS.1, (IsBand.faceNext_row h (j := k) i).2.1]
  have hexact : ∀ k ∈ bandRays J, ∀ i ≤ H, ∀ c : ZMod 4, ((ray p₀ edge k i).1, c) ∈ S ↔
      InBand J k (decide (i < H)) (ray p₀ edge k i).2 c := by
    intro k hk i hi c
    have hne₀ := hband.clear hk i hi
    have hr := hrules _ hne₀
    have hnear : k ∈ J → nearCorner (ray p₀ edge k i) ∈ S ∧
        (oppEnd (ray p₀ edge k i) ∈ S ↔ i < H) :=
      fun hkJ => ⟨(hH i hi k hkJ).2.1, hflag i hi k hkJ⟩
    have hfar' : k - 1 ∈ J → ray p₀ edge k i ∈ S ∧
        (((ray p₀ edge k i).1, (ray p₀ edge k i).2 + 1) ∈ S ↔ i < H) := fun hkJ => by
      have h1 := (hH i hi _ hkJ).2.2
      have h2 := (hfar i (hH i hi) _ hkJ).trans (hflag i hi _ hkJ)
      rw [sub_add_cancel] at h1 h2
      exact ⟨h1, h2⟩
    have hcases : c = (ray p₀ edge k i).2 - 1 ∨ c = (ray p₀ edge k i).2 ∨
        c = (ray p₀ edge k i).2 + 1 ∨ c = (ray p₀ edge k i).2 + 2 := by
      have key : ∀ c r : ZMod 4, c = r - 1 ∨ c = r ∨ c = r + 1 ∨ c = r + 2 := by decide
      exact key _ _
    have key : ∀ r : ZMod 4, r - 1 ≠ r ∧ r - 1 ≠ r + 1 ∧ r - 1 ≠ r + 2 ∧ r ≠ r + 1 ∧ r ≠ r + 2 ∧
        r + 1 ≠ r + 2 := by decide
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := key (ray p₀ edge k i).2
    simp only [InBand, decide_eq_true_eq]
    simp only [bandRays, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold nearCorner oppEnd at hnear hr
    by_cases hkJ : k ∈ J <;> by_cases hkJ' : k - 1 ∈ J
    · obtain ⟨a₁, a₂⟩ := hnear hkJ
      obtain ⟨b₁, b₂⟩ := hfar' hkJ'
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [hkJ, hkJ', a₁, a₂, b₁, b₂, n₁, n₂, n₃, n₄, n₅, n₆, n₁.symm, n₂.symm, n₃.symm,
          n₄.symm, n₅.symm, n₆.symm]
    · obtain ⟨a₁, a₂⟩ := hnear hkJ
      have o := hout₁ k hkJ hkJ' i hi
      have o' := hr.2.1 a₁ o
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [hkJ, hkJ', a₁, a₂, o, o', n₁, n₂, n₃, n₄, n₅, n₆, n₁.symm, n₂.symm, n₃.symm,
          n₄.symm, n₅.symm, n₆.symm]
    · obtain ⟨b₁, b₂⟩ := hfar' hkJ'
      have o : ((ray p₀ edge k i).1, (ray p₀ edge k i).2 - 1) ∉ S := hout₂ k hkJ hkJ' i hi
      have o' := hr.2.2 b₁ o
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [hkJ, hkJ', b₁, b₂, o, o', n₁, n₂, n₃, n₄, n₅, n₆, n₁.symm, n₂.symm, n₃.symm,
          n₄.symm, n₅.symm, n₆.symm]
    · exact absurd hk (not_or.2 ⟨hkJ, hkJ'⟩)
  -- so the band is all of the polygon
  have hu := hband.isFaceUnion h
  have hsub : ∀ d ∈ bandSet p₀ edge J H, d ∈ S := fun d hd => by
    rcases mem_bandSet.1 hd with ⟨hp, hj⟩ | ⟨k, hk, i, hi, he, hin⟩
    · rw [show d = (p₀, d.2) from Prod.ext hp rfl]
      exact (hmemJ _).2 hj
    · rw [show d = ((ray p₀ edge k i).1, d.2) from Prod.ext he rfl]
      exact (hexact k hk i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _).2 hin
  have hsame : ∀ a ∈ bandSet p₀ edge J H, ∀ b ∈ S, a.1 = b.1 → b ∈ bandSet p₀ edge J H :=
    fun a ha b hb hab => by
    rw [show b = (a.1, b.2) from Prod.ext hab.symm rfl] at hb ⊢
    rcases mem_bandSet.1 ha with ⟨hp, -⟩ | ⟨k, hk, i, hi, he, -⟩
    · rw [hp] at hb ⊢
      exact (hband.mem_bandSet_point _).2 ((hmemJ _).1 hb)
    · have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [he] at hb ⊢
      exact (hband.mem_bandSet_ray h hk hi' _).2 ((hexact k hk i hi' _).1 hb)
  have hSeq : S = bandSet p₀ edge J H := by
    refine Finset.Subset.antisymm (fun b hb => ?_) hsub
    refine ((isEmbeddedDisc_iff h.edge_edge hS.1).1 hdisc).2.2.2 (· ∈ bandSet p₀ edge J H)
      (fun a _ b hb hab ha => ?_) (p₀, j₀) ((hmemJ j₀).2 hj₀) ((hband.mem_bandSet_point _).2 hj₀)
      b hb
    rcases hab with e | e | e
    · exact hsame a ha b hb (Prod.ext_iff.1 e).1
    · exact hsame a ha b hb (Prod.ext_iff.1 e).1
    · rw [← e]
      exact (hu.1 a).2 ha
  -- the jumps at the crossings of the band tell the ends
  have hjump : ∀ k ∈ bandRays J, ∀ i ≤ H,
      (if decide (i < H) = true then (0 : ℤ) else
        if k ∈ J then (if k - 1 ∈ J then 0 else 1) else -1) =
      (if (ray p₀ edge k i).1 ∈ y then 1 else 0) -
        (if (ray p₀ edge k i).1 ∈ x then 1 else 0) := fun k hk i hi => by
    have hd := (jump_form S _ x y).2 (hloc.domain _ (hband.clear hk i hi))
    simp only [hexact k hk i hi] at hd
    rwa [(IsBand.band_count J hJ k hk _ _ (ray_loop h (hband.clear hk) hi).1).2.2.2.2] at hd
  refine ⟨H, hband, ⟨fun k hk hk' => ?_, fun k hk hk' => ?_, fun k hk hk' i hi hm => ?_,
    fun p hp hends => ?_⟩, hSeq⟩
  · have := hjump k (IsBand.mem_bandRays hk).1 H le_rfl
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, if_false, hk, hk', if_true] at this
    exact (indicator_sub_cases _ _).1 this.symm
  · have := hjump k (Finset.mem_filter.2 ⟨Finset.mem_univ k, Or.inr hk'⟩) H le_rfl
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, if_false, hk] at this
    exact (indicator_sub_cases _ _).2.1 this.symm
  · refine hloc.empty _ hm ?_
    refine (congrArg Finset.card (Finset.filter_congr fun c _ =>
      hexact k (IsBand.mem_bandRays hk).1 i hi.le c)).trans ?_
    have key : ∀ r : ZMod 4, (univ.filter fun c => (c = r - 1 ∨ c = r + 2) ∨
        (c = r ∨ c = r + 1)).card = 4 := by decide
    refine (congrArg Finset.card (Finset.filter_congr fun c _ => ?_)).trans
      (key (ray p₀ edge k i).2)
    simp [InBand, hk, hk', hi]
  · have hd := (jump_form S p x y).2 (hloc.domain p hp)
    by_cases hex : ∃ k ∈ bandRays J, ∃ i ≤ H, p = (ray p₀ edge k i).1
    · obtain ⟨k, hk, i, hi, rfl⟩ := hex
      have hj := hjump k hk i hi
      by_cases hlt : i < H
      · rw [if_pos (decide_eq_true hlt)] at hj
        exact (indicator_sub_cases _ _).2.2 hj.symm
      · obtain rfl : i = H := le_antisymm hi (not_lt.1 hlt)
        have hone : ¬(k ∈ J ↔ k - 1 ∉ J) := fun hone => hends k hk hone rfl
        simp only [bandRays, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        obtain ⟨hkJ, hkJ'⟩ : k ∈ J ∧ k - 1 ∈ J := by tauto
        simp only [lt_irrefl, decide_false, Bool.false_eq_true, if_false, hkJ, hkJ', if_true] at hj
        exact (indicator_sub_cases _ _).2.2 hj.symm
    · have hno : ∀ c, (p, c) ∉ S := fun c hm => by
        rw [hSeq] at hm
        rcases mem_bandSet.1 hm with ⟨e, -⟩ | ⟨k, hk, i, hi, e, -⟩
        · exact hp e
        · exact hex ⟨k, hk, i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), e⟩
      simp only [hno, if_false, add_zero, sub_zero] at hd
      exact (indicator_sub_cases _ _).2.2 hd.symm

/-- The points of a generator on the two loops are one. -/
theorem loop_point_unique (hx : IsBorderedGenerator p₀ low up x) {p q : Fin m} (hp : p ∈ x)
    (hq : q ∈ x) {s t : Fin 2} (hs : low p = Sum.inr s) (ht : low q = Sum.inr t) : p = q :=
  Finset.card_le_one.1 hx.2.2.2.le p (Finset.mem_filter.2 ⟨hp, s, hs⟩) q
    (Finset.mem_filter.2 ⟨hq, t, ht⟩)

/-- Two rows at which a ray meets the generator are one. -/
theorem row_unique (h : IsLoopCode p₀ edge low P) (hx : IsBorderedGenerator p₀ low up x)
    {k : ZMod 4} {H H' : ℕ} (hc : IsClear p₀ edge k H) (hc' : IsClear p₀ edge k H')
    (hm : (ray p₀ edge k H).1 ∈ x) (hm' : (ray p₀ edge k H').1 ∈ x) : H = H' := by
  have he := loop_point_unique hx hm hm' (ray_loop h hc le_rfl).2 (ray_loop h hc' le_rfl).2
  rcases Nat.le_total H H' with hle | hle
  · exact ray_crossing_injective h hc' hle le_rfl he
  · exact ray_crossing_injective h hc le_rfl hle he

open Classical in
/-- **Between two generators one band at most is counted.** -/
theorem labelCount_eq_band (h : IsLoopCode p₀ edge low P) (hJ : IsRun J)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y) :
    labelCount p₀ edge P J x y =
      if ∃ H, IsBand p₀ edge P J H ∧ BandEnds p₀ edge J H x y then 1 else 0 := by
  obtain ⟨k, hk, hk'⟩ : ∃ k, k ∉ J ∧ k - 1 ∈ J := by
    rcases hJ with rfl | rfl | rfl | rfl <;> decide
  have hk₀ : k ∈ bandRays J := Finset.mem_filter.2 ⟨Finset.mem_univ k, Or.inr hk'⟩
  rw [labelCount]
  split_ifs with hex
  · obtain ⟨H, hb, he⟩ := hex
    have hb' := hb.isCountedPolygon h hx hy he
    have hone : (Finset.univ.filter fun S => IsFaceUnion edge P S ∧
        IsCountedPolygon p₀ edge S x y ∧ pointLabels p₀ S = J) = {bandSet p₀ edge J H} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.isFaceUnion h, hb'⟩, fun S hS => ?_⟩
      obtain ⟨-, hu, hc, hl⟩ := Finset.mem_filter.1 hS
      obtain ⟨H', hb₂, he₂, rfl⟩ := exists_isBand h hJ hu hc hx hy hl
      rw [row_unique h hx (hb.clear hk₀) (hb₂.clear hk₀) (he.far k hk hk').1 (he₂.far k hk hk').1]
    rw [hone, Finset.card_singleton, Nat.cast_one]
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ hS => ?_), Nat.cast_zero]
    obtain ⟨H', hb₂, he₂, -⟩ := exists_isBand h hJ hS.1 hS.2.1 hx hy hS.2.2
    exact hex ⟨H', hb₂, he₂⟩

end BorderedFloer.CodeGluing
