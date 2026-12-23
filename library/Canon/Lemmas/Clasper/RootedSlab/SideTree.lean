/-
The constituents beyond the edges of a tree of places.
-/
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem

/-!
# The sides of the edges of a tree of places

The constituents beyond an edge are the constituent at its far end and those beyond the other
edges at that constituent, and these parts are disjoint.  In a tree set a constituent has one or
three places, the free places number one more than the degree, and beyond the edge at a free
place lies everything else.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.mem_side_node`, `disjoint_side`: the parts of a side.
* `Clasper.TreeSurgery.PlaceSystem.IsTreeSet.exists_slot`, `ncard_free`, `con_mem_side`.
* `Clasper.TreeSurgery.PlaceSystem.ncard_free_side_add`: free places beyond a node.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TreeSurgery.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} {S : PlaceSystem o ι V}

/-- An edge at a constituent beyond the edge at `x`, other than that edge, stays beyond it. -/
theorem con_partner_mem_side {x z : ι} (hz : S.con z ∈ S.side x) (h : z ≠ S.partner x) :
    S.con (S.partner z) ∈ S.side x :=
  hz.tail ⟨z, fun e => S.con_notMem_side x (e ▸ hz), h, rfl, rfl⟩

/-- The only edge into the side of `x` is the edge at `x`. -/
theorem eq_of_edge_into_side {x z : ι} (h : S.con z ∉ S.side x)
    (h' : S.con (S.partner z) ∈ S.side x) : z = x := by
  by_contra hne
  refine h ?_
  have := con_partner_mem_side h' fun e => hne (by
    rw [← S.partner_partner z, e, S.partner_partner])
  rwa [S.partner_partner] at this

/-- Beyond different edges at one constituent there are different constituents. -/
theorem disjoint_side {a b : ι} (h : S.con a = S.con b) (hne : a ≠ b) :
    Disjoint (S.side a) (S.side b) := by
  refine disjoint_left.2 fun c hc => ?_
  induction hc with
  | refl =>
    intro hb
    refine S.con_notMem_side b (h ▸ ?_)
    have := con_partner_mem_side hb fun e => hne (by
      rw [← S.partner_partner a, e, S.partner_partner])
    rwa [S.partner_partner] at this
  | @tail c' c hpre hstep ih =>
    intro hb
    obtain ⟨z, -, -, rfl, rfl⟩ := hstep
    obtain rfl := eq_of_edge_into_side ih hb
    exact S.con_notMem_side a (h ▸ hpre)

/-- A constituent beyond the edge at `x` is that at its far end or lies beyond another edge
there. -/
theorem mem_side_node {x : ι} {c : V} (hc : c ∈ S.side x) :
    c = S.con (S.partner x) ∨
      ∃ w, S.con w = S.con (S.partner x) ∧ w ≠ S.partner x ∧ c ∈ S.side w := by
  induction hc with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    obtain ⟨z, -, hz', rfl, rfl⟩ := hstep
    rcases ih with h | ⟨w, hw, hw', hc'⟩
    · exact Or.inr ⟨z, h, hz', Relation.ReflTransGen.refl⟩
    · by_cases hzw : z = S.partner w
      · exact Or.inl (by rw [hzw, S.partner_partner, hw])
      · exact Or.inr ⟨w, hw, hw', con_partner_mem_side hc' hzw⟩

/-- Beyond an edge with a free far end lies one constituent. -/
theorem side_eq_of_isFree {x : ι} (h : S.IsFree univ (S.partner x)) :
    S.side x = {S.con (S.partner x)} :=
  Subset.antisymm (fun _ hc => (mem_side_node hc).resolve_right fun ⟨w, hw, hw', _⟩ =>
    hw' (h.2 w (mem_univ w) hw)) (singleton_subset_iff.2 Relation.ReflTransGen.refl)

namespace IsTreeSet

variable {C : Set ι} {m : ℕ}

/-- A place which is not free in a tree set has places in the set at every slot of its
constituent. -/
theorem exists_slot (hC : S.IsTreeSet C m) :
    ∀ z ∈ C, ¬ S.IsFree C z → ∀ s, ∃ w ∈ C, S.con w = S.con z ∧ S.slot w = s := by
  induction hC with
  | edge x =>
    intro z hz hnf
    refine absurd ⟨hz, fun y hy he => ?_⟩ hnf
    rcases hz with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd he (S.con_partner_ne z)
    · exact absurd he (S.con_partner_ne y).symm
    · rfl
  | @grow C m y₀ y₁ y₂ hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ ih =>
    set R : Set ι := {y₁, S.partner y₁, y₂, S.partner y₂} with hR
    have hnode : ∀ z, S.con z = S.con y₀ → ∀ s, ∃ w ∈ C ∪ R, S.con w = S.con z ∧
        S.slot w = s := by
      intro z hz s
      have key : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
      rcases key (S.slot y₀) (S.slot y₁) (S.slot y₂) s
        (fun e => h₀₁ (S.eq_of_slot _ _ h₁ e.symm)) (fun e => h₀₂ (S.eq_of_slot _ _ h₂ e.symm))
        (fun e => h₁₂ (S.eq_of_slot _ _ (h₁.trans h₂.symm) e)) with e | e | e
      · exact ⟨y₀, Or.inl hy₀.1, hz.symm, e.symm⟩
      · exact ⟨y₁, by simp [hR], h₁.trans hz.symm, e.symm⟩
      · exact ⟨y₂, by simp [hR], h₂.trans hz.symm, e.symm⟩
    intro z hz hnf
    by_cases h0 : S.con z = S.con y₀
    · exact hnode z h0
    have hnf' : ∃ w ∈ C ∪ R, S.con w = S.con z ∧ w ≠ z := by
      by_contra h
      exact hnf ⟨hz, fun w hw he => by_contra fun hne => h ⟨w, hw, he, hne⟩⟩
    obtain ⟨w, hw, he, hne⟩ := hnf'
    have hz₁₂ : S.con (S.partner y₁) ≠ S.con (S.partner y₂) := fun e =>
      h₁₂ (S.eq_of_con_eq (h₁.trans h₂.symm) e)
    have hzC : z ∈ C ∧ w ∈ C := by
      rcases hz with hz | rfl | rfl | rfl | rfl <;> rcases hw with hw | rfl | rfl | rfl | rfl <;>
        first
          | exact ⟨hz, hw⟩
          | exact absurd rfl hne
          | exact absurd h₁ h0
          | exact absurd h₂ h0
          | exact absurd (he.symm.trans h₁) h0
          | exact absurd (he.symm.trans h₂) h0
          | exact absurd he (hf₁ _ hw)
          | exact absurd he (hf₂ _ hw)
          | exact absurd he.symm (hf₁ _ hz)
          | exact absurd he.symm (hf₂ _ hz)
          | exact absurd he hz₁₂
          | exact absurd he.symm hz₁₂
    intro s
    obtain ⟨u, hu, hu'⟩ := ih z hzC.1 (fun h => hne (h.2 w hzC.2 he)) s
    exact ⟨u, Or.inl hu, hu'⟩

/-- A tree set is connected. -/
theorem eq_of_isClosedIn (hC : S.IsTreeSet C m) :
    ∀ T, S.IsClosedIn C T → T.Nonempty → T = C := by
  induction hC with
  | edge x =>
    rintro T ⟨hsub, hp, -⟩ ⟨z, hz⟩
    refine Subset.antisymm hsub (insert_subset ?_ (singleton_subset_iff.2 ?_))
    · rcases hsub hz with rfl | rfl
      · exact hz
      · exact S.partner_partner x ▸ hp _ hz
    · rcases hsub hz with rfl | rfl
      · exact hp _ hz
      · exact hz
  | @grow C m y₀ y₁ y₂ hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ ih =>
    rintro T ⟨hsub, hp, hc⟩ ⟨z, hz⟩
    have hpC : ∀ z ∈ C, S.partner z ∈ C := fun _ hz => hC.partner_mem hz
    have hclosed : S.IsClosedIn C (T ∩ C) :=
      ⟨inter_subset_right, fun u hu => ⟨hp u hu.1, hpC u hu.2⟩,
        fun u hu v hv he => ⟨hc u hu.1 v (Or.inl hv) he, hv⟩⟩
    have hmem : y₀ ∈ T → T = C ∪ {y₁, S.partner y₁, y₂, S.partner y₂} := by
      intro h0
      have hTC := ih _ hclosed ⟨y₀, h0, hy₀.1⟩
      have m₁ : y₁ ∈ T := hc y₀ h0 y₁ (by simp) h₁
      have m₂ : y₂ ∈ T := hc y₀ h0 y₂ (by simp) h₂
      refine Subset.antisymm hsub (union_subset (hTC ▸ inter_subset_left) ?_)
      simp [insert_subset_iff, m₁, m₂, hp _ m₁, hp _ m₂]
    rcases hsub hz with hzC | rfl | rfl | rfl | rfl
    · exact hmem ((ih _ hclosed ⟨z, hz, hzC⟩).symm.subset hy₀.1).1
    · exact hmem (hc z hz y₀ (Or.inl hy₀.1) h₁.symm)
    · have := hp _ hz
      rw [S.partner_partner] at this
      exact hmem (hc y₁ this y₀ (Or.inl hy₀.1) h₁.symm)
    · exact hmem (hc z hz y₀ (Or.inl hy₀.1) h₂.symm)
    · have := hp _ hz
      rw [S.partner_partner] at this
      exact hmem (hc y₂ this y₀ (Or.inl hy₀.1) h₂.symm)

/-- The free places of a tree set number one more than its degree. -/
theorem ncard_free (hC : S.IsTreeSet C m) : {z | S.IsFree C z}.ncard = m + 1 := by
  induction hC with
  | edge x =>
    have h : {z | S.IsFree {x, S.partner x} z} = {x, S.partner x} := by
      refine Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, fun y hy he => ?_⟩⟩
      rcases hz with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd he (S.con_partner_ne z)
      · exact absurd he (S.con_partner_ne y).symm
      · rfl
    rw [h, ncard_pair (S.partner_ne x).symm]
  | @grow C m y₀ y₁ y₂ hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ ih =>
    set R : Set ι := {y₁, S.partner y₁, y₂, S.partner y₂} with hR
    have hz₁₂ : S.con (S.partner y₁) ≠ S.con (S.partner y₂) := fun e =>
      h₁₂ (S.eq_of_con_eq (h₁.trans h₂.symm) e)
    have c₁ : S.con (S.partner y₁) ≠ S.con y₀ := h₁ ▸ S.con_partner_ne y₁
    have c₂ : S.con (S.partner y₂) ≠ S.con y₀ := h₂ ▸ S.con_partner_ne y₂
    have hset : {z | S.IsFree (C ∪ R) z} =
        ({z | S.IsFree C z} \ {y₀}) ∪ {S.partner y₁, S.partner y₂} := by
      ext z
      constructor
      · intro hz
        have hz0 : S.con z ≠ S.con y₀ := fun e => by
          have e0 := hz.2 y₀ (Or.inl hy₀.1) e.symm
          exact h₀₁ (e0 ▸ hz.2 y₁ (by simp [hR]) (h₁.trans e.symm))
        rcases hz.1 with h | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨⟨h, fun w hw => hz.2 w (Or.inl hw)⟩, fun e => hz0 (by rw [e])⟩
        · exact absurd h₁ hz0
        · simp
        · exact absurd h₂ hz0
        · simp
      · rintro (⟨hz, hne⟩ | rfl | rfl)
        · have hz0 : S.con z ≠ S.con y₀ := fun e => hne (hy₀.2 z hz.1 e)
          refine ⟨Or.inl hz.1, ?_⟩
          rintro w (hw | rfl | rfl | rfl | rfl) he
          · exact hz.2 w hw he
          · exact absurd (he.symm.trans h₁) hz0
          · exact absurd he.symm (hf₁ z hz.1)
          · exact absurd (he.symm.trans h₂) hz0
          · exact absurd he.symm (hf₂ z hz.1)
        · refine ⟨by simp [hR], ?_⟩
          rintro w (hw | rfl | rfl | rfl | rfl) he
          · exact absurd he (hf₁ w hw)
          · exact absurd (he.symm.trans h₁) c₁
          · rfl
          · exact absurd (he.symm.trans h₂) c₁
          · exact absurd he.symm hz₁₂
        · refine ⟨by simp [hR], ?_⟩
          rintro w (hw | rfl | rfl | rfl | rfl) he
          · exact absurd he (hf₂ w hw)
          · exact absurd (he.symm.trans h₁) c₂
          · exact absurd he hz₁₂
          · exact absurd (he.symm.trans h₂) c₂
          · rfl
    have hfin : {z | S.IsFree C z}.Finite := (IsTreeSet.finite hC).subset fun z hz => hz.1
    have hd : Disjoint ({z | S.IsFree C z} \ {y₀}) {S.partner y₁, S.partner y₂} := by
      refine disjoint_right.2 ?_
      rintro z (rfl | rfl) hz
      · exact hf₁ _ hz.1.1 rfl
      · exact hf₂ _ hz.1.1 rfl
    rw [hset, ncard_union_eq hd hfin.sdiff (Set.toFinite _),
      ncard_pair fun e => hz₁₂ (by rw [e])]
    have := ncard_sdiff_singleton_add_one (show y₀ ∈ {z | S.IsFree C z} from hy₀) hfin
    omega

/-- Beyond the edge at a free place of a whole tree lie all other places. -/
theorem con_mem_side {k : ℕ} (hC : S.IsTreeSet univ k) {p : ι} (hp : S.IsFree univ p) {y : ι}
    (hy : y ≠ p) : S.con y ∈ S.side p := by
  have hT : S.IsClosedIn univ {z | z = p ∨ S.con z ∈ S.side p} := by
    refine ⟨subset_univ _, ?_, ?_⟩
    · rintro z (rfl | hz)
      · exact Or.inr Relation.ReflTransGen.refl
      · by_cases h : z = S.partner p
        · exact Or.inl (h ▸ S.partner_partner p)
        · exact Or.inr (con_partner_mem_side hz h)
    · rintro z (rfl | hz) w - he
      · exact Or.inl (hp.2 w (mem_univ w) he)
      · exact Or.inr (show S.con w ∈ S.side p from he ▸ hz)
  exact ((Set.ext_iff.1 (hC.eq_of_isClosedIn _ hT ⟨p, Or.inl rfl⟩) y).2
    (mem_univ y)).resolve_left hy

/-- Beyond the edge at a free place of a tree of degree `k` there are `k` free places. -/
theorem ncard_free_side {k : ℕ} (hC : S.IsTreeSet univ k) {p : ι} (hp : S.IsFree univ p) :
    {y | S.IsFree univ y ∧ S.con y ∈ S.side p}.ncard = k := by
  have h : {y | S.IsFree univ y} \ {p} = {y | S.IsFree univ y ∧ S.con y ∈ S.side p} :=
    Set.ext fun y => ⟨fun hy => ⟨hy.1, hC.con_mem_side hp hy.2⟩,
      fun hy => ⟨hy.1, fun e => S.con_notMem_side p (e ▸ hy.2)⟩⟩
  rw [← h, ncard_sdiff_singleton_of_mem (show p ∈ {y | S.IsFree univ y} from hp), hC.ncard_free,
    Nat.add_sub_cancel]

end IsTreeSet

/-- The free places beyond an edge into a node are those beyond the other two edges there. -/
theorem ncard_free_side_add [Finite ι] {x a b : ι} (ha : S.con a = S.con (S.partner x))
    (hb : S.con b = S.con (S.partner x)) (ha' : a ≠ S.partner x) (hb' : b ≠ S.partner x)
    (hab : a ≠ b)
    (hall : ∀ w, S.con w = S.con (S.partner x) → w = S.partner x ∨ w = a ∨ w = b) :
    {y | S.IsFree univ y ∧ S.con y ∈ S.side x}.ncard =
      {y | S.IsFree univ y ∧ S.con y ∈ S.side a}.ncard +
        {y | S.IsFree univ y ∧ S.con y ∈ S.side b}.ncard := by
  rw [← ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext y
    constructor
    · rintro ⟨hy, hc⟩
      rcases mem_side_node hc with h | ⟨w, hw, hw', hcw⟩
      · exact absurd ((hy.2 a (mem_univ a) (ha.trans h.symm)).trans
          (hy.2 b (mem_univ b) (hb.trans h.symm)).symm) hab
      · rcases (hall w hw).resolve_left hw' with rfl | rfl
        · exact Or.inl ⟨hy, hcw⟩
        · exact Or.inr ⟨hy, hcw⟩
    · rintro (⟨hy, hc⟩ | ⟨hy, hc⟩)
      · exact ⟨hy, (S.side_subset ha ha').subset hc⟩
      · exact ⟨hy, (S.side_subset hb hb').subset hc⟩
  · exact disjoint_left.2 fun y h h' =>
      disjoint_left.1 (disjoint_side (ha.trans hb.symm) hab) h.2 h'.2

end Clasper.TreeSurgery.PlaceSystem
