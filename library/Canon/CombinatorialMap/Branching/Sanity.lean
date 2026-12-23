import Canon.CombinatorialMap.Branching
import Canon.FockGoncharov.RibbonGraph
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.CombinatorialMap.Orientation
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for trivalent maps and branchings

The tests show that a map is trivalent exactly when every vertex has three darts, so that a
trivalent map has `2 E = 3 V`; that trivalent maps are the trivalent ribbon graphs of the library;
that on a trivalent map a branching is an orientation with one edge in and two out, or two in and
one out, at every vertex, which singles out one dart there; that the reverse of a branching is a
branching; that a height function on the faces gives a branching, as an order of the vertices does
for a triangulation; and that a map has a branching exactly when no vertex has a single dart, so
every trivalent map has one. The examples are the theta graph, whose branchings are listed, the
tetrahedron, and three maps that are not trivalent.
-/

namespace CombinatorialMapB

namespace BranchingTest

section General

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- A map is trivalent exactly when every vertex has exactly three darts. -/
theorem isTrivalent_iff_card_darts :
    M.IsTrivalent ↔ ∀ v, Nat.card {d // M.vert d = v} = 3 := by
  have key : ∀ d, (M.rot (M.rot (M.rot d)) = d ∧ M.rot d ≠ d) ↔
      Function.minimalPeriod M.rot d = 3 := by
    intro d
    constructor
    · rintro ⟨h3, h1⟩
      have hper : Function.IsPeriodicPt M.rot 3 d := h3
      rcases (Nat.dvd_prime Nat.prime_three).1 hper.minimalPeriod_dvd with h | h
      · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h) h1
      · exact h
    · intro h
      refine ⟨?_, fun h1 => ?_⟩
      · have := Function.isPeriodicPt_minimalPeriod M.rot d
        rw [h] at this
        exact this
      · have := Function.minimalPeriod_eq_one_iff_isFixedPt.2 h1
        omega
  constructor
  · intro h v
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    rw [card_darts_at_vert, ← key]
    exact h d
  · intro h d
    rw [key, ← card_darts_at_vert]
    exact h _

/-- A trivalent map has three darts for each vertex, and twice as many edges as thrice its
vertices: `2 E = 3 V`. -/
theorem two_mul_card_edge_of_isTrivalent (h : M.IsTrivalent) :
    Nat.card D = 3 * Nat.card V ∧ 2 * Nat.card E = 3 * Nat.card V := by
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  have hV : Nat.card D = 3 * Nat.card V := by
    rw [card_darts_eq_sum M.vert, Finset.sum_congr rfl fun v _ =>
      (isTrivalent_iff_card_darts M).1 h v]
    simp [mul_comm]
  have hE : Nat.card D = 2 * Nat.card E := by
    rw [card_darts_eq_sum M.edge, Finset.sum_congr rfl fun e _ => card_darts_of_edge M e]
    simp [mul_comm]
  exact ⟨hV, by omega⟩


/-- In a trivalent map the darts at the vertex of a dart `d` are `d`, `rot d` and
`rot (rot d)`. -/
theorem vert_eq_iff_of_isTrivalent (h : M.IsTrivalent) (d d' : D) :
    M.vert d' = M.vert d ↔ d' = d ∨ d' = M.rot d ∨ d' = M.rot (M.rot d) := by
  constructor
  · intro hv
    obtain ⟨n, rfl⟩ := ((M.vert_eq_iff d d').1 hv.symm).exists_nat_pow_eq
    have hper : Function.IsPeriodicPt M.rot 3 d := (h d).1
    rw [← Equiv.Perm.iterate_eq_pow, ← hper.iterate_mod_apply n]
    have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases n % 3
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact vert_rot_eq M d
    · rw [vert_rot_eq, vert_rot_eq]

/-- Reversing all the edges of a branching gives a branching. -/
theorem isBranching_flip {dir : E → D} (h : M.IsBranching dir) :
    M.IsBranching fun e => M.flip (dir e) := by
  obtain ⟨h1, h2⟩ := h
  have hkey : ∀ d, M.flip (dir (M.edge d)) = d ↔ dir (M.edge d) ≠ d := by
    intro d
    rcases (M.edge_eq_iff d (dir (M.edge d))).1 (h1 _).symm with h | h
    · rw [h]
      simp [M.flip_ne]
    · rw [h, M.flip_flip]
      simp [M.flip_ne]
  refine ⟨fun e => by rw [edge_flip_eq, h1], fun v => ?_⟩
  obtain ⟨⟨d, hd, hl⟩, ⟨d', hd', hl'⟩⟩ := h2 v
  exact ⟨⟨d', hd', (hkey d').2 hl'⟩, ⟨d, hd, fun h => (hkey d).1 h hl⟩⟩

/-- On a trivalent map an orientation is a branching exactly when, at every vertex, the three
darts neither all leave nor all enter: one edge comes in and two go out, or two come in and one
goes out. -/
theorem isBranching_iff_of_isTrivalent (hM : M.IsTrivalent) (dir : E → D) :
    M.IsBranching dir ↔ (∀ e, M.edge (dir e) = e) ∧
      ∀ d, ¬ (dir (M.edge d) = d ∧ dir (M.edge (M.rot d)) = M.rot d ∧
          dir (M.edge (M.rot (M.rot d))) = M.rot (M.rot d)) ∧
        ¬ (dir (M.edge d) ≠ d ∧ dir (M.edge (M.rot d)) ≠ M.rot d ∧
          dir (M.edge (M.rot (M.rot d))) ≠ M.rot (M.rot d)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d => ⟨?_, ?_⟩⟩
    · rintro ⟨ha, hb, hc⟩
      obtain ⟨-, d', hd', hl'⟩ := h2 (M.vert d)
      rcases (vert_eq_iff_of_isTrivalent M hM d d').1 hd' with rfl | rfl | rfl
      exacts [hl' ha, hl' hb, hl' hc]
    · rintro ⟨ha, hb, hc⟩
      obtain ⟨⟨d', hd', hl'⟩, -⟩ := h2 (M.vert d)
      rcases (vert_eq_iff_of_isTrivalent M hM d d').1 hd' with rfl | rfl | rfl
      exacts [ha hl', hb hl', hc hl']
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    have hr : M.vert (M.rot d) = M.vert d := vert_rot_eq M d
    have hr2 : M.vert (M.rot (M.rot d)) = M.vert d := by rw [vert_rot_eq, vert_rot_eq]
    obtain ⟨hsrc, hsnk⟩ := h2 d
    constructor
    · by_contra hne
      exact hsnk ⟨fun h => hne ⟨d, rfl, h⟩, fun h => hne ⟨_, hr, h⟩, fun h => hne ⟨_, hr2, h⟩⟩
    · by_contra hne
      refine hsrc ⟨?_, ?_, ?_⟩
      · by_contra h
        exact hne ⟨d, rfl, h⟩
      · by_contra h
        exact hne ⟨_, hr, h⟩
      · by_contra h
        exact hne ⟨_, hr2, h⟩

/-- In a branching of a trivalent map every vertex has exactly one odd dart: a dart that leaves
the vertex while the other two enter it, or enters it while the other two leave. -/
theorem existsUnique_odd_dart (hM : M.IsTrivalent) {dir : E → D} (h : M.IsBranching dir) (v : V) :
    ∃! r, M.vert r = v ∧ (dir (M.edge r) = r ↔ dir (M.edge (M.rot r)) ≠ M.rot r) ∧
      (dir (M.edge r) = r ↔ dir (M.edge (M.rot (M.rot r))) ≠ M.rot (M.rot r)) := by
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  obtain ⟨hsrc, hsnk⟩ := ((isBranching_iff_of_isTrivalent M hM dir).1 h).2 d
  have h3 : M.rot (M.rot (M.rot d)) = d := (hM d).1
  have h01 : M.rot d ≠ d := (hM d).2
  have h12 : M.rot (M.rot d) ≠ M.rot d := (hM (M.rot d)).2
  have h02 : M.rot (M.rot d) ≠ d := fun h => h01 (by
    have := congrArg M.rot h
    rw [h3] at this
    exact this.symm)
  have hr : M.vert (M.rot d) = M.vert d := vert_rot_eq M d
  have hr2 : M.vert (M.rot (M.rot d)) = M.vert d := by rw [vert_rot_eq, vert_rot_eq]
  simp only [ExistsUnique, and_imp]
  by_cases ha : dir (M.edge d) = d <;> by_cases hb : dir (M.edge (M.rot d)) = M.rot d <;>
    by_cases hc : dir (M.edge (M.rot (M.rot d))) = M.rot (M.rot d)
  · exact absurd ⟨ha, hb, hc⟩ hsrc
  · refine ⟨M.rot (M.rot d), ⟨hr2, by rw [h3]; tauto, by rw [h3]; tauto⟩, fun r hr hr1 hr2 => ?_⟩
    rcases (vert_eq_iff_of_isTrivalent M hM d r).1 hr with rfl | rfl | rfl
    · tauto
    · rw [h3] at hr2; tauto
    · rfl
  · refine ⟨M.rot d, ⟨hr, by tauto, by rw [h3]; tauto⟩, fun r hr hr1 hr2 => ?_⟩
    rcases (vert_eq_iff_of_isTrivalent M hM d r).1 hr with rfl | rfl | rfl
    · tauto
    · rfl
    · rw [h3] at hr1; tauto
  · refine ⟨d, ⟨rfl, by tauto, by tauto⟩, fun r hr hr1 hr2 => ?_⟩
    rcases (vert_eq_iff_of_isTrivalent M hM d r).1 hr with rfl | rfl | rfl
    · rfl
    · rw [h3] at hr2; tauto
    · rw [h3] at hr1 hr2; tauto
  · refine ⟨d, ⟨rfl, by tauto, by tauto⟩, fun r hr hr1 hr2 => ?_⟩
    rcases (vert_eq_iff_of_isTrivalent M hM d r).1 hr with rfl | rfl | rfl
    · rfl
    · rw [h3] at hr2; tauto
    · rw [h3] at hr1 hr2; tauto
  · refine ⟨M.rot d, ⟨hr, by tauto, by rw [h3]; tauto⟩, fun r hr hr1 hr2 => ?_⟩
    rcases (vert_eq_iff_of_isTrivalent M hM d r).1 hr with rfl | rfl | rfl
    · tauto
    · rfl
    · rw [h3] at hr1; tauto
  · refine ⟨M.rot (M.rot d), ⟨hr2, by rw [h3]; tauto, by rw [h3]; tauto⟩, fun r hr hr1 hr2 => ?_⟩
    rcases (vert_eq_iff_of_isTrivalent M hM d r).1 hr with rfl | rfl | rfl
    · tauto
    · rw [h3] at hr2; tauto
    · rfl
  · exact absurd ⟨ha, hb, hc⟩ hsnk


/-- A height function on the faces gives a branching: if every edge is oriented so that the face
on its left is lower than the face on its right, no vertex is a source or a sink. On the dual
triangulation this is the branching given by an order of the vertices. -/
theorem isBranching_of_height (h : F → ℤ) (dir : E → D) (h1 : ∀ e, M.edge (dir e) = e)
    (h2 : ∀ e, h (M.face (dir e)) < h (M.face (M.flip (dir e)))) : M.IsBranching dir := by
  refine ⟨h1, fun v => ?_⟩
  obtain ⟨d₀, hd₀⟩ := M.vert_surjective v
  have : Nonempty {d // M.vert d = v} := ⟨⟨d₀, hd₀⟩⟩
  have hprev : ∀ d, M.vert d = v → M.vert (M.rot.symm d) = v := by
    intro d hd
    rw [← hd, ← vert_rot_eq M (M.rot.symm d), Equiv.apply_symm_apply]
  constructor
  · by_contra hne
    obtain ⟨⟨d, hd⟩, hmin⟩ := Finite.exists_min fun d : {d // M.vert d = v} => h (M.face d.1)
    have hin : dir (M.edge d) = M.flip d := by
      rcases (M.edge_eq_iff d (dir (M.edge d))).1 (h1 _).symm with h | h
      · exact absurd ⟨d, hd, h⟩ hne
      · exact h
    have hlt := h2 (M.edge d)
    rw [hin, M.flip_flip, face_flip_eq] at hlt
    exact absurd (hmin ⟨M.rot.symm d, hprev d hd⟩) (not_le.2 hlt)
  · by_contra hne
    obtain ⟨⟨d, hd⟩, hmax⟩ := Finite.exists_max fun d : {d // M.vert d = v} => h (M.face d.1)
    have hout : dir (M.edge d) = d := by
      by_contra h
      exact hne ⟨d, hd, h⟩
    have hlt := h2 (M.edge d)
    rw [hout, face_flip_eq] at hlt
    exact absurd (hmax ⟨M.rot.symm d, hprev d hd⟩) (not_le.2 hlt)

/-- A map has a branching exactly when no vertex has a single dart. In particular every trivalent
map has one. -/
theorem exists_isBranching_iff : (∃ dir, M.IsBranching dir) ↔ ∀ d, M.rot d ≠ d := by
  classical
  constructor
  · rintro ⟨dir, -, h2⟩ d hd
    obtain ⟨⟨d₁, hd₁, hl₁⟩, ⟨d₂, hd₂, hl₂⟩⟩ := h2 (M.vert d)
    have hfix : ∀ d', M.vert d' = M.vert d → d' = d := by
      intro d' h'
      obtain ⟨i, rfl⟩ := (M.vert_eq_iff d d').1 h'.symm
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hd i
    rw [hfix d₁ hd₁] at hl₁
    rw [hfix d₂ hd₂] at hl₂
    exact hl₂ hl₁
  · intro hrot
    have : Fintype D := Fintype.ofFinite D
    -- two copies of the darts; at each vertex two darts are paired, the others are paired with
    -- their copies
    let a : V → D := Function.surjInv M.vert_surjective
    have ha : ∀ v, M.vert (a v) = v := Function.surjInv_eq M.vert_surjective
    let τ : D × Bool → D × Bool := fun x =>
      if x.1 = a (M.vert x.1) then (M.rot x.1, x.2)
      else if x.1 = M.rot (a (M.vert x.1)) then (M.rot.symm x.1, x.2) else (x.1, !x.2)
    have hτ : ∀ x, τ (τ x) = x := by
      rintro ⟨d, i⟩
      by_cases h1 : d = a (M.vert d)
      · have h2 : M.rot d ≠ a (M.vert (M.rot d)) := by
          rw [vert_rot_eq, ← h1]
          exact hrot d
        have h3 : M.rot d = M.rot (a (M.vert (M.rot d))) := by
          rw [vert_rot_eq, ← h1]
        simp only [τ, if_pos h1, if_neg h2, if_pos h3, Equiv.symm_apply_apply]
      · by_cases h2 : d = M.rot (a (M.vert d))
        · have h3 : M.rot.symm d = a (M.vert (M.rot.symm d)) := by
            have hv : M.vert (M.rot.symm d) = M.vert d := by
              rw [← vert_rot_eq M (M.rot.symm d), Equiv.apply_symm_apply]
            rw [hv, Equiv.symm_apply_eq]
            exact h2
          simp only [τ, if_neg h1, if_pos h2, if_pos h3, Equiv.apply_symm_apply]
        · simp only [τ, if_neg h1, if_neg h2, Bool.not_not]
    have hτ' : ∀ x, τ x ≠ x := by
      rintro ⟨d, i⟩
      by_cases h1 : d = a (M.vert d)
      · simp only [τ, if_pos h1, ne_eq, Prod.mk.injEq, and_true]
        exact hrot d
      · by_cases h2 : d = M.rot (a (M.vert d))
        · simp only [τ, if_neg h1, if_pos h2, ne_eq, Prod.mk.injEq, and_true]
          rw [Equiv.symm_apply_eq]
          exact fun h => hrot d h.symm
        · simp only [τ, if_neg h1, if_neg h2, ne_eq, Prod.mk.injEq, true_and]
          cases i <;> simp
    let φ : D × Bool → D × Bool := fun x => (M.flip x.1, x.2)
    have hφ : ∀ x, φ (φ x) = x := fun x => by simp [φ, M.flip_flip]
    have hφ' : ∀ x, φ x ≠ x := fun x h => M.flip_ne x.1 (congrArg Prod.fst h)
    let τe : Equiv.Perm (D × Bool) := ⟨τ, τ, hτ, hτ⟩
    let φe : Equiv.Perm (D × Bool) := ⟨φ, φ, hφ, hφ⟩
    have hcard := card_orientations φe τe hφ hφ' hτ hτ'
    have hpos : 0 < Fintype.card
        {o : D × Bool → Bool // (∀ x, o (φe x) = !o x) ∧ ∀ x, o (τe x) = !o x} := by
      rw [hcard]
      positivity
    obtain ⟨o, ho1, ho2⟩ := Fintype.card_pos_iff.1 hpos
    -- the orientation: each edge starts at its dart marked by `o` in the first copy
    let r : E → D := Function.surjInv M.edge_surjective
    have hr : ∀ e, M.edge (r e) = e := Function.surjInv_eq M.edge_surjective
    let dir : E → D := fun e => if o (r e, false) then r e else M.flip (r e)
    have hdir : ∀ d, dir (M.edge d) = d ↔ o (d, false) = true := by
      intro d
      have hx : d = r (M.edge d) ∨ d = M.flip (r (M.edge d)) :=
        (M.edge_eq_iff (r (M.edge d)) d).1 (hr _)
      have hflip : o (M.flip (r (M.edge d)), false) = !o (r (M.edge d), false) :=
        ho1 (r (M.edge d), false)
      show (if o (r (M.edge d), false) = true then r (M.edge d) else M.flip (r (M.edge d))) = d ↔ _
      generalize r (M.edge d) = x at hx hflip ⊢
      rcases hx with rfl | rfl
      · by_cases ho : o (d, false) = true
        · simp [ho]
        · simp [ho, M.flip_ne]
      · by_cases ho : o (x, false) = true
        · simp [ho, hflip, (M.flip_ne x).symm]
        · simp [ho, hflip]
    refine ⟨dir, fun e => ?_, fun v => ?_⟩
    · by_cases ho : o (r e, false) = true
      · simp only [dir, if_pos ho, hr]
      · simp only [dir, if_neg ho, edge_flip_eq, hr]
    · have hpair : o (M.rot (a v), false) = !o (a v, false) := by
        have := ho2 (a v, false)
        have hτa : τe (a v, false) = (M.rot (a v), false) := by
          show τ (a v, false) = _
          simp only [τ, ha, if_true]
        rw [hτa] at this
        exact this
      have hv : M.vert (M.rot (a v)) = v := by rw [vert_rot_eq, ha]
      by_cases ho : o (a v, false) = true
      · refine ⟨⟨a v, ha v, (hdir _).2 ho⟩, ⟨M.rot (a v), hv, fun h => ?_⟩⟩
        rw [hdir, hpair, ho] at h
        exact absurd h (by simp)
      · refine ⟨⟨M.rot (a v), hv, (hdir _).2 ?_⟩, ⟨a v, ha v, fun h => ho ((hdir _).1 h)⟩⟩
        rw [hpair]
        simpa using ho

/-- Every trivalent map has a branching. -/
theorem exists_isBranching_of_isTrivalent (h : M.IsTrivalent) : ∃ dir, M.IsBranching dir :=
  (exists_isBranching_iff M).2 fun d => (h d).2

end General

/-! ### Trivalent ribbon graphs -/

section RibbonGraph

variable {D V E F : Type*} [Finite D]

/-- The ends of the edges of a map can be written as pairs of an edge and a Boolean. -/
theorem exists_ends (M : CombinatorialMapB D V E F) :
    ∃ f : D ≃ E × Bool, ∀ d, (f d).1 = M.edge d ∧ f (M.flip d) = FockGoncharov.otherEnd (f d) := by
  choose t ht using M.edge_surjective
  have hflip : ∀ d, M.edge (M.flip d) = M.edge d := fun d =>
    (M.edge_eq_iff _ _).2 (Or.inr (M.flip_flip d).symm)
  let g : E × Bool → D := fun p => bif p.2 then M.flip (t p.1) else t p.1
  have hg : ∀ p, M.edge (g p) = p.1 := by
    rintro ⟨e, _ | _⟩
    · exact ht e
    · exact (hflip _).trans (ht e)
  have hgf : ∀ p, M.flip (g p) = g (FockGoncharov.otherEnd p) := by
    rintro ⟨e, _ | _⟩
    · rfl
    · exact M.flip_flip _
  have hinj : Function.Injective g := by
    rintro ⟨e, a⟩ ⟨e', b⟩ h
    obtain rfl : e = e' := (hg _).symm.trans ((congrArg M.edge h).trans (hg _))
    cases a <;> cases b
    · rfl
    · exact absurd h.symm (M.flip_ne _)
    · exact absurd h (M.flip_ne _)
    · rfl
  have hsurj : Function.Surjective g := fun d => by
    rcases (M.edge_eq_iff (t (M.edge d)) d).1 (ht _) with h | h
    · exact ⟨(M.edge d, false), h.symm⟩
    · exact ⟨(M.edge d, true), h.symm⟩
  refine ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).symm, fun d => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj d
  have hs : ∀ q, (Equiv.ofBijective g ⟨hinj, hsurj⟩).symm (g q) = q := fun q =>
    (Equiv.ofBijective g ⟨hinj, hsurj⟩).symm_apply_apply q
  rw [hgf, hs, hs, hg]
  exact ⟨rfl, rfl⟩

/-- **Trivalent maps are trivalent ribbon graphs.**  A map is trivalent exactly when its darts can
be written as the ends of its edges in such a way that the rotation is that of a trivalent ribbon
graph. -/
theorem isTrivalent_iff_exists_ends (M : CombinatorialMapB D V E F) :
    M.IsTrivalent ↔ ∃ (Γ : FockGoncharov.TrivalentRibbonGraph E) (f : D ≃ E × Bool), ∀ d,
      (f d).1 = M.edge d ∧ f (M.flip d) = FockGoncharov.otherEnd (f d) ∧
        f (M.rot d) = Γ.rot (f d) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_ends M
    refine ⟨⟨(f.symm.trans M.rot).trans f, fun p => ?_, fun p hp => ?_⟩, f, fun d =>
      ⟨(hf d).1, (hf d).2, ?_⟩⟩
    · simp [(h (f.symm p)).1]
    · exact (h (f.symm p)).2 (f.injective (hp.trans (f.apply_symm_apply p).symm))
    · simp
  · rintro ⟨Γ, f, hf⟩ d
    refine ⟨f.injective ?_, fun h => Γ.rot_ne (f d) ?_⟩
    · rw [(hf _).2.2, (hf _).2.2, (hf _).2.2, Γ.rot_rot_rot]
    · rw [← (hf d).2.2, h]

/-- Every trivalent ribbon graph with finitely many edges is a trivalent map: its vertices are the
triples of edge ends that the rotation permutes, and its faces are the holes. -/
theorem exists_isTrivalent_of_ribbonGraph [Finite E] (Γ : FockGoncharov.TrivalentRibbonGraph E) :
    ∃ M : CombinatorialMapB (E × Bool) (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) E Γ.Hole,
      M.IsTrivalent ∧ M.rot = Γ.rot ∧ M.flip = FockGoncharov.otherEnd ∧ M.face = Γ.hole :=
  ⟨{ rot := Γ.rot
     flip := FockGoncharov.otherEnd
     vert := Quotient.mk _
     edge := Prod.fst
     face := Γ.hole
     flip_flip := fun ⟨_, b⟩ => by cases b <;> rfl
     flip_ne := fun p h => by simpa [FockGoncharov.otherEnd] using congrArg Prod.snd h
     vert_surjective := Quotient.mk_surjective
     edge_surjective := fun e => ⟨(e, false), rfl⟩
     face_surjective := Quotient.mk_surjective
     vert_eq_iff := fun _ _ => Quotient.eq
     edge_eq_iff := fun p q => by
       obtain ⟨e, a⟩ := p
       obtain ⟨e', b⟩ := q
       cases a <;> cases b <;> simp [FockGoncharov.otherEnd, eq_comm]
     face_eq_iff := fun _ _ => Quotient.eq },
    fun p => ⟨Γ.rot_rot_rot p, Γ.rot_ne p⟩, rfl, rfl, rfl⟩

end RibbonGraph

section Examples

/-- The theta graph on the sphere is trivalent. -/
theorem thetaSphere_isTrivalent : thetaSphere.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- The theta graph on the torus is trivalent. -/
theorem thetaTorus_isTrivalent : thetaTorus.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- The tetrahedron is trivalent. -/
theorem tetrahedron_isTrivalent : tetrahedron.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- The theta graph on the torus with a vertex cut off is trivalent. -/
theorem truncatedThetaTorus_isTrivalent : truncatedThetaTorus.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- A single edge, whose two vertices have one dart each, is not trivalent. -/
theorem segmentSphere_not_isTrivalent : ¬ segmentSphere.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- A loop, whose vertex has two darts, is not trivalent. -/
theorem loopSphere_not_isTrivalent : ¬ loopSphere.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- The figure eight, whose vertex has four darts, is not trivalent. -/
theorem figureEightSphere_not_isTrivalent : ¬ figureEightSphere.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- The branchings of the theta graph: each edge is given one of its two darts, and the three
edges do not all point from the vertex `0` to the vertex `1`, nor all from `1` to `0`. So six of
the eight orientations are branchings. -/
theorem thetaSphere_isBranching_iff (dir : Fin 3 → Fin 6) :
    thetaSphere.IsBranching dir ↔
      (∀ e, thetaSphere.edge (dir e) = e) ∧ dir ≠ ![0, 1, 2] ∧ dir ≠ ![3, 4, 5] := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · rintro rfl
      obtain ⟨-, d, hd, hl⟩ := h2 0
      revert d
      decide
    · rintro rfl
      obtain ⟨⟨d, hd, hl⟩, -⟩ := h2 0
      revert d
      decide
  · rintro ⟨h1, h2, h3⟩
    have h0 : dir 0 = 0 ∨ dir 0 = 3 := by
      have := h1 0
      generalize dir 0 = x at this
      revert x
      decide
    have h1' : dir 1 = 1 ∨ dir 1 = 4 := by
      have := h1 1
      generalize dir 1 = x at this
      revert x
      decide
    have h2' : dir 2 = 2 ∨ dir 2 = 5 := by
      have := h1 2
      generalize dir 2 = x at this
      revert x
      decide
    rcases h0 with a | a <;> rcases h1' with b | b <;> rcases h2' with c | c
    all_goals
      have hd : dir = ![dir 0, dir 1, dir 2] := by
        funext i
        fin_cases i <;> rfl
      rw [a, b, c] at hd
      subst hd
      first
        | exact absurd rfl h2
        | exact absurd rfl h3
        | (unfold IsBranching; decide)

/-- The same orientation is a branching of the theta graph on the torus. -/
theorem thetaTorus_isBranching : thetaTorus.IsBranching ![0, 1, 5] := by
  unfold IsBranching
  decide

/-- The tetrahedron with its faces numbered `0, 1, 2, 3` and every edge oriented so that the
lower face is on its left: a branching, given by the height function. -/
theorem tetrahedron_isBranching : tetrahedron.IsBranching ![0, 6, 9, 11, 5, 8] :=
  isBranching_of_height tetrahedron (fun p => (p : ℤ)) _ (by decide) (by decide)

/-- An orientation of the tetrahedron with a source and no sink is not a branching: the three
edges at the vertex `0` leave it and the other three edges form an oriented triangle. -/
theorem tetrahedron_not_isBranching_source : ¬ tetrahedron.IsBranching ![0, 1, 2, 11, 5, 8] := by
  unfold IsBranching
  decide

/-- The reverse orientation, with a sink and no source, is not a branching either. -/
theorem tetrahedron_not_isBranching_sink : ¬ tetrahedron.IsBranching ![3, 6, 9, 4, 7, 10] := by
  unfold IsBranching
  decide

/-- A loop has a branching, although it is not trivalent: the loop leaves its vertex at one end
and enters it at the other. -/
theorem loopSphere_isBranching : loopSphere.IsBranching ![0] := by
  unfold IsBranching
  decide

/-- A single edge has no branching: each of its two vertices is a source or a sink. -/
theorem segmentSphere_not_isBranching (dir : Fin 1 → Fin 2) : ¬ segmentSphere.IsBranching dir :=
  fun h => (exists_isBranching_iff segmentSphere).1 ⟨dir, h⟩ 0 rfl

end Examples

end BranchingTest

end CombinatorialMapB
