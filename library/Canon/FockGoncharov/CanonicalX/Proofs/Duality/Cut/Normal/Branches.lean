import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Branch
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Chart
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Petal

/-!
# The branches of a band chart

Beyond every free oriented edge of a band chart hangs a branch whose stems are free and whose
leaves are loops and bands. Since the heights drop along the turns between free edges, no edge
is met twice on the way down, so such a branch is simple. In a normal chart a branch with a node
has bands as leaves only.

## Main definitions

* `Below`: the free oriented edges reached by turns from a given one.

## Main results

* `IsBandChart.simple_of_hangs`: such a branch is simple.
* `IsBandChart.exists_branch`: every free oriented edge carries one.
* `IsNormal.leafEdges_mem`: in a normal chart the leaves below a node are bands.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The oriented edge `x` is reached from `d` by turns into edges that are neither loops nor in
`B`. -/
def Below (Γ : TrivalentRibbonGraph E) (B : Set E) (d x : E × Bool) : Prop :=
  Relation.ReflTransGen
    (fun a b => IsTreeEdge Γ B b.1 ∧ (b = Γ.left a ∨ b = Γ.right a)) d x

/-- Below a tree edge there are only tree edges. -/
theorem Below.free {B : Set E} {d x : E × Bool} (h : Below Γ B d x) (hd : IsTreeEdge Γ B d.1) :
    IsTreeEdge Γ B x.1 := by
  induction h with
  | refl => exact hd
  | tail _ hs _ => exact hs.1

/-- A turn read backwards is a turn. -/
theorem turn_otherEnd {a b : E × Bool} (h : b = Γ.left a ∨ b = Γ.right a) :
    otherEnd a = Γ.left (otherEnd b) ∨ otherEnd a = Γ.right (otherEnd b) := by
  rcases h with rfl | rfl
  · exact Or.inr (by rw [right_apply, otherEnd_otherEnd_eq, rot_left])
  · exact Or.inl ((left_eq_iff Γ _ _).2 (by rw [otherEnd_otherEnd_eq, right_apply])).symm

/-- A way down read backwards. -/
theorem Below.reverse {B : Set E} {d x : E × Bool} (h : Below Γ B d x)
    (hd : IsTreeEdge Γ B d.1) : Below Γ B (otherEnd x) (otherEnd d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hs ih =>
    exact Relation.ReflTransGen.head (b := otherEnd b) ⟨Below.free (x := b) hab hd,
      turn_otherEnd hs.2⟩ ih

/-- The two ends that turn into `x`. -/
theorem turn_cases {q x : E × Bool} (h : x = Γ.left q ∨ x = Γ.right q) :
    otherEnd q = Γ.rot x ∨ otherEnd q = Γ.rot (Γ.rot x) := by
  rcases h with rfl | rfl
  · exact Or.inl (rot_left Γ q).symm
  · exact Or.inr (by rw [right_apply, Γ.rot_rot_rot])

section Heights

variable {B : Set E} {h : E × Bool → ℕ}
  (hh : ∀ d d' : E × Bool, IsTreeEdge Γ B d.1 → IsTreeEdge Γ B d'.1 →
    (d' = Γ.left d ∨ d' = Γ.right d) → h d' < h d)

include hh

/-- The height does not grow downwards. -/
theorem Below.height_le {d x : E × Bool} (hx : Below Γ B d x) (hd : IsTreeEdge Γ B d.1) :
    h x ≤ h d := by
  induction hx with
  | refl => exact le_rfl
  | tail hab hs ih => exact ((hh _ _ (Below.free hab hd) hs.1 hs.2).trans_le ih).le

/-- No way down from one child leads back into the vertex through the other one. -/
theorem not_below_otherEnd_of_rot {a b : E × Bool} (ha : IsTreeEdge Γ B a.1)
    (hab : Γ.rot a = b ∨ Γ.rot b = a) : ¬ Below Γ B a (otherEnd b) := fun hx => by
  have ht : a = Γ.left (otherEnd b) ∨ a = Γ.right (otherEnd b) := hab.imp
    (fun e => ((left_eq_iff Γ _ _).2 (by rw [otherEnd_otherEnd_eq, e])).symm)
    (fun e => by rw [right_apply, otherEnd_otherEnd_eq, e])
  exact absurd (hh _ _ (hx.free ha) ha ht) (not_lt.2 (hx.height_le hh ha))

/-- No way down returns along its first edge. -/
theorem not_below_otherEnd {d : E × Bool} (hd : IsTreeEdge Γ B d.1) :
    ¬ Below Γ B d (otherEnd d) := by
  induction hn : h d using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    intro hx
    rcases hx.cases_head with e | ⟨c, ⟨hc, hct⟩, hcx⟩
    · exact otherEnd_ne d e.symm
    rcases Relation.ReflTransGen.cases_tail hcx with e | ⟨q, hq, -, hqt⟩
    · rcases turn_cases hct with e' | e' <;> rw [← e] at e'
      · exact Γ.rot_ne (otherEnd d) e'.symm
      · exact rot_rot_ne Γ (otherEnd d) e'.symm
    obtain ⟨q', rfl⟩ : ∃ q', q = otherEnd q' := ⟨otherEnd q, (otherEnd_otherEnd_eq q).symm⟩
    -- the children of `d` are `c` and the edge behind the last step
    have hcd : h c < n := hn ▸ hh d c hd hc hct
    rcases eq_or_ne q' c with rfl | hne
    · exact ih _ hcd hc rfl hq
    refine not_below_otherEnd_of_rot hh hc ?_ hq
    have e1 := turn_cases hqt
    rw [otherEnd_otherEnd_eq] at e1
    rcases turn_cases hct with e2 | e2 <;> rw [e2] at e1 <;> simp only [Γ.rot_rot_rot] at e1 <;>
      rcases e1 with e1 | e1
    · exact Or.inr (by rw [e1, Γ.rot_rot_rot])
    · exact absurd e1 hne
    · exact absurd e1 hne
    · exact Or.inl e1.symm

/-- The ways down from the two children of a free edge end on different edges. -/
theorem fst_ne_of_below {d p₁ p₂ x y : E × Bool} (hd : IsTreeEdge Γ B d.1)
    (h₁ : IsTreeEdge Γ B p₁.1) (h₂ : IsTreeEdge Γ B p₂.1)
    (r₁ : Γ.rot (otherEnd d) = p₁) (r₂ : Γ.rot p₁ = p₂) (r₃ : Γ.rot p₂ = otherEnd d)
    (hx : Below Γ B p₁ x) (hy : Below Γ B p₂ y) : x.1 ≠ y.1 := by
  have ne12 : p₁ ≠ p₂ := fun e => Γ.rot_ne p₁ (r₂.trans e.symm)
  have k1 : ¬ Below Γ B p₁ (otherEnd p₂) := not_below_otherEnd_of_rot hh h₁ (Or.inl r₂)
  -- a way that comes to a child from the outside comes from `d` or returns
  have child : ∀ {p p' : E × Bool}, IsTreeEdge Γ B p.1 → IsTreeEdge Γ B p'.1 →
      (∀ q, (p = Γ.left q ∨ p = Γ.right q) → q = d ∨ q = otherEnd p') →
      (p' = Γ.left d ∨ p' = Γ.right d) → p ≠ p' → ¬ Below Γ B p' p := by
    intro p p' hp hp' hpred hturn' hne hpp
    rcases Relation.ReflTransGen.cases_tail hpp with e | ⟨q, hq, -, hqt⟩
    · exact hne e
    rcases hpred q hqt with rfl | rfl
    · exact absurd (hh _ _ hd hp' hturn') (not_lt.2 (Below.height_le hh hq hp'))
    · exact not_below_otherEnd hh hp' hq
  have hl : p₂ = Γ.left d := ((left_eq_iff Γ _ _).2 r₃).symm
  have hr : p₁ = Γ.right d := by rw [right_apply, r₁]
  have pred₁ : ∀ q, (p₁ = Γ.left q ∨ p₁ = Γ.right q) → q = d ∨ q = otherEnd p₂ := fun q hq => by
    rcases turn_cases hq with e | e <;> rw [r₂] at e
    · exact Or.inr (by rw [← e, otherEnd_otherEnd_eq])
    · exact Or.inl (otherEnd.injective (e.trans r₃))
  have pred₂ : ∀ q, (p₂ = Γ.left q ∨ p₂ = Γ.right q) → q = d ∨ q = otherEnd p₁ := fun q hq => by
    rcases turn_cases hq with e | e <;> rw [r₃] at e
    · exact Or.inl (otherEnd.injective e)
    · exact Or.inr (by rw [← r₁, ← e, otherEnd_otherEnd_eq])
  -- two ways into the same end
  have same : ∀ z, Below Γ B p₁ z → ¬ Below Γ B p₂ z := by
    intro z hz
    induction hz with
    | refl => exact child h₁ h₂ pred₁ (Or.inl hl) ne12
    | @tail p z hp hs ih =>
      intro hz2
      rcases Relation.ReflTransGen.cases_tail hz2 with e | ⟨q, hq, -, hqt⟩
      · exact child h₂ h₁ pred₂ (Or.inr hr) ne12.symm (e ▸ hp.tail hs)
      rcases eq_or_ne q p with rfl | hne
      · exact ih hq
      have hne' : otherEnd q ≠ otherEnd p := fun e => hne (otherEnd.injective e)
      have step : otherEnd q = Γ.left p ∨ otherEnd q = Γ.right p := by
        rcases turn_cases hs.2 with e | e <;> rcases turn_cases hqt with e' | e'
        · exact absurd (e'.trans e.symm) hne'
        · exact Or.inr (by rw [right_apply, e, e'])
        · exact Or.inl ((left_eq_iff Γ _ _).2 (by rw [e, e'])).symm
        · exact absurd (e'.trans e.symm) hne'
      exact k1 ((hp.tail (c := otherEnd q) ⟨Below.free (x := q) hq h₂, step⟩).trans
        (Below.reverse hq h₂))
  intro he
  obtain ⟨e, i⟩ := x
  obtain ⟨e', j⟩ := y
  obtain rfl : e = e' := he
  by_cases hij : i = j
  · exact same _ hx (hij ▸ hy)
  · refine k1 (hx.trans ?_)
    have h4 := hy.reverse h₂
    rwa [show otherEnd (e, j) = (e, i) by cases i <;> cases j <;> simp_all [otherEnd]] at h4

end Heights

/-- Every stem of a branch with free stems is reached by a turn from its oriented edge. -/
theorem Branch.Hangs.exists_below {B : Set E} {d : E × Bool} {t : Branch E}
    (ht : t.Hangs Γ d) (hs : ∀ e ∈ t.stems, IsTreeEdge Γ B e) {e : E} (he : e ∈ t.stems) :
    ∃ c x, (c = Γ.left d ∨ c = Γ.right d) ∧ IsTreeEdge Γ B c.1 ∧ Below Γ B c x ∧ x.1 = e := by
  induction t generalizing d with
  | loop l => simp [Branch.stems] at he
  | band a b h => simp [Branch.stems] at he
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨r₁, r₂, r₃⟩, g₁, g₂⟩ := ht
    simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp, forall_and] at hs
    obtain ⟨f₁, f₂, s₁, s₂⟩ := hs
    have hl : p₂ = Γ.left d := ((left_eq_iff Γ _ _).2 r₃).symm
    have hr : p₁ = Γ.right d := by rw [right_apply, r₁]
    simp only [Branch.stems, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · exact ⟨p₁, p₁, Or.inr hr, f₁, Relation.ReflTransGen.refl, rfl⟩
    · exact ⟨p₂, p₂, Or.inl hl, f₂, Relation.ReflTransGen.refl, rfl⟩
    · obtain ⟨c, x, hc, hf, hx, rfl⟩ := ih₁ g₁ s₁ he
      exact ⟨p₁, x, Or.inr hr, f₁, Relation.ReflTransGen.head ⟨hf, hc⟩ hx, rfl⟩
    · obtain ⟨c, x, hc, hf, hx, rfl⟩ := ih₂ g₂ s₂ he
      exact ⟨p₂, x, Or.inl hl, f₂, Relation.ReflTransGen.head ⟨hf, hc⟩ hx, rfl⟩

variable [DecidableEq E] {B : Finset E}

omit [DecidableEq E] in
/-- **A branch with free stems and other leaves is simple.** -/
theorem IsBandChart.simple_of_hangs (hc : IsBandChart Γ B) {d : E × Bool} {t : Branch E}
    (hd : IsTreeEdge Γ B d.1) (ht : t.Hangs Γ d) (hs : ∀ e ∈ t.stems, IsTreeEdge Γ B e)
    (hl : ∀ e ∈ t.leafEdges, ¬ IsTreeEdge Γ B e) : t.Simple d := by
  obtain ⟨h, hh⟩ := hc.exists_height
  refine ⟨?_, fun e he hle => hl e hle ?_⟩
  swap
  · rcases List.mem_cons.1 he with rfl | he
    exacts [hd, hs e he]
  clear hl
  induction t generalizing d with
  | loop l => simp [Branch.stems]
  | band a b h => simp [Branch.stems]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    have ht' := ht
    obtain ⟨⟨r₁, r₂, r₃⟩, g₁, g₂⟩ := ht'
    have hs' := hs
    simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp, forall_and] at hs'
    obtain ⟨f₁, f₂, s₁, s₂⟩ := hs'
    have below : ∀ {p : E × Bool} {u : Branch E}, u.Hangs Γ p →
        (∀ e ∈ u.stems, IsTreeEdge Γ B e) → ∀ e ∈ p.1 :: u.stems,
          ∃ x, Below Γ B p x ∧ x.1 = e := by
      intro p u hu hus e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨p, Relation.ReflTransGen.refl, rfl⟩
      · obtain ⟨c, x, hcp, hcf, hx, rfl⟩ := hu.exists_below hus he
        exact ⟨x, Relation.ReflTransGen.head ⟨hcf, hcp⟩ hx, rfl⟩
    refine List.nodup_cons.2 ⟨fun he => ?_, ?_⟩
    · obtain ⟨c, x, hct, hcf, hx, hxe⟩ := ht.exists_below hs he
      rcases Reversal.eq_or_eq_otherEnd hxe with rfl | rfl
      · exact absurd (hh x c hd hcf hct) (not_lt.2 (hx.height_le hh hcf))
      · exact not_below_otherEnd hh hd (Relation.ReflTransGen.head ⟨hcf, hct⟩ hx)
    · have hperm : (Branch.node p₁ p₂ t₁ t₂).stems.Perm
          ((p₁.1 :: t₁.stems) ++ (p₂.1 :: t₂.stems)) :=
        List.Perm.cons _ List.perm_middle.symm
      rw [hperm.nodup_iff, List.nodup_append]
      refine ⟨ih₁ f₁ g₁ s₁, ih₂ f₂ g₂ s₂, fun a ha b hb => ?_⟩
      obtain ⟨x, hx, rfl⟩ := below g₁ s₁ a ha
      obtain ⟨y, hy, rfl⟩ := below g₂ s₂ b hb
      exact fst_ne_of_below hh hd f₁ f₂ r₁ r₂ r₃ hx hy

/-- **The branch at a free edge.** -/
theorem IsBandChart.exists_branch (hc : IsBandChart Γ B) {d : E × Bool}
    (hd : IsTreeEdge Γ B d.1) :
    ∃ t : Branch E, t.Hangs Γ d ∧ t.Simple d ∧ (∀ e ∈ t.stems, IsTreeEdge Γ B e) ∧
      ∀ e ∈ t.leafEdges, Γ.IsLoop e ∨ e ∈ B := by
  suffices ∃ t : Branch E, t.Hangs Γ d ∧ (∀ e ∈ t.stems, IsTreeEdge Γ B e) ∧
      ∀ e ∈ t.leafEdges, Γ.IsLoop e ∨ e ∈ B by
    obtain ⟨t, ht, hs, hl⟩ := this
    exact ⟨t, ht, hc.simple_of_hangs hd ht hs fun e he h =>
      (hl e he).elim h.1 h.2, hs, hl⟩
  obtain ⟨h, hh⟩ := hc.exists_height
  induction hn : h d using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have r₁ : Γ.rot (otherEnd d) = Γ.right d := (right_apply Γ d).symm
    have r₃ : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
    have r₂ : Γ.rot (Γ.right d) = Γ.left d :=
      Γ.rot.injective (by rw [r₃, ← r₁, Γ.rot_rot_rot])
    rcases hc.head_cases hd with ⟨f₁, f₂⟩ | ⟨hl, e⟩ | ⟨hr, hl, hb⟩
    · obtain ⟨t₁, g₁, s₁, l₁⟩ := ih _ (hn ▸ hh d _ hd f₁ (Or.inr rfl)) f₁ rfl
      obtain ⟨t₂, g₂, s₂, l₂⟩ := ih _ (hn ▸ hh d _ hd f₂ (Or.inl rfl)) f₂ rfl
      refine ⟨.node (Γ.right d) (Γ.left d) t₁ t₂, ⟨⟨r₁, r₂, r₃⟩, g₁, g₂⟩, ?_, ?_⟩
      · simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp, forall_and]
        exact ⟨f₁, f₂, s₁, s₂⟩
      · simp only [Branch.leafEdges, List.mem_append, or_imp, forall_and]
        exact ⟨fun e he => l₁ e he, fun e he => l₂ e he⟩
    · refine ⟨.loop (Γ.right d), ⟨r₁, e, by rw [← e, r₂, r₃]⟩, by simp [Branch.stems], ?_⟩
      simp [Branch.leafEdges, hl]
    · refine ⟨.band (Γ.right d) (Γ.left d) (Γ.rot (otherEnd (Γ.left d))),
        ⟨r₁, r₂, r₃, ?_, rfl⟩, by simp [Branch.stems], ?_⟩
      · refine Prod.ext ((hb.rot_fst _).trans rfl) (Bool.eq_not.2 fun h => ?_)
        exact otherEnd_ne (Γ.right d)
          (Γ.rot.injective ((Prod.ext (hb.rot_fst _) h).trans r₂.symm))
      · simp [Branch.leafEdges, hr, hl]

omit [DecidableEq E] in
/-- **Below a node of a normal chart all leaves are bands.** -/
theorem IsNormal.leafEdges_mem {D : Γ.Hole → ℤ} (hn : IsNormal Γ B D) {d p₁ p₂ : E × Bool}
    {t₁ t₂ : Branch E} (ht : (Branch.node p₁ p₂ t₁ t₂).Hangs Γ d) (hd : IsTreeEdge Γ B d.1)
    (hs : ∀ e ∈ (Branch.node p₁ p₂ t₁ t₂).stems, IsTreeEdge Γ B e)
    (hl : ∀ e ∈ (Branch.node p₁ p₂ t₁ t₂).leafEdges, Γ.IsLoop e ∨ e ∈ B) :
    ∀ e ∈ (Branch.node p₁ p₂ t₁ t₂).leafEdges, e ∈ B := by
  obtain ⟨⟨r₁, r₂, r₃⟩, g₁, g₂⟩ := ht
  simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp, forall_and] at hs
  obtain ⟨f₁, f₂, s₁, s₂⟩ := hs
  simp only [Branch.leafEdges, List.mem_append, or_imp, forall_and] at hl ⊢
  suffices key : ∀ (t : Branch E) (p : E × Bool), t.Hangs Γ p →
      IsTreeEdge Γ B (Γ.rot p).1 → (∀ e ∈ t.stems, IsTreeEdge Γ B e) → IsTreeEdge Γ B p.1 →
      (∀ e ∈ t.leafEdges, Γ.IsLoop e ∨ e ∈ B) → ∀ e ∈ t.leafEdges, e ∈ B from
    ⟨key t₁ p₁ g₁ (by rw [r₂]; exact f₂) s₁ f₁ hl.1,
      key t₂ p₂ g₂ (by rw [r₃]; exact hd) s₂ f₂ hl.2⟩
  intro t
  induction t with
  | loop l =>
    intro p ⟨e1, e2, e3⟩ hq _ _ _
    have hy := hn l e2
    rw [e3, otherEnd_otherEnd_eq] at hy
    rcases hy with hy | ⟨hy, -⟩
    exacts [absurd hy hq.1, absurd hy hq.2]
  | band a b h =>
    intro p ⟨e1, e2, e3, e4, _⟩ _ _ hp hl e he
    refine (hl e he).resolve_left fun hloop => ?_
    -- a band edge that is a loop puts both of its ends at one vertex
    have no : b ≠ otherEnd a := fun e => Γ.rot_ne (otherEnd p)
      (by rw [e1, ← e3, e, e4, e, otherEnd_otherEnd_eq])
    simp only [Branch.leafEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rcases (Reversal.isLoop_iff_rot Γ a).1 hloop with e | e
      · exact no (e2.symm.trans e)
      · exact no (by rw [← otherEnd_otherEnd_eq b, ← e4, e])
    · rcases (Reversal.isLoop_iff_rot Γ b).1 hloop with e | e
      · exact hp.1 (by rwa [otherEnd.injective (e3.symm.trans e)])
      · exact no (by rw [← Γ.rot.injective (e.trans e2.symm), otherEnd_otherEnd_eq])
  | node q₁ q₂ u₁ u₂ ih₁ ih₂ =>
    intro p ⟨⟨e1, e2, e3⟩, k₁, k₂⟩ _ hs hp hl
    simp only [Branch.stems, List.forall_mem_cons, List.mem_append, or_imp, forall_and] at hs
    simp only [Branch.leafEdges, List.mem_append, or_imp, forall_and] at hl ⊢
    exact ⟨ih₁ q₁ k₁ (by rw [e2]; exact hs.2.1) hs.2.2.1 hs.1 hl.1,
      ih₂ q₂ k₂ (by rw [e3]; exact hp) hs.2.2.2 hs.2.1 hl.2⟩

end ConjectureProofs.FGDuality.Cut
